import OMAStatements.S_mo_173052

-- Problem mo-173052: there are conditional distributions p(theta; x, z) on pairs of bits such that
-- p(true; true, true) is strictly larger than p(theta; true, z) for every other (theta, z), and yet
-- sum_z p(true; true, z) < sum_z p(false; true, z).
-- Upstream: statements/mo-173052.lean (declaration OMA.S_mo_173052.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Example. For theta = true: p(true, true) = 3/10, p(true, false) = 0, p(false, true) = 7/10,
-- p(false, false) = 0. For theta = false: p(true, true) = p(true, false) = 1/4, p(false, true) = 1/2,
-- p(false, false) = 0. Then 3/10 > 0, 1/4, 1/4, while 3/10 + 0 < 1/4 + 1/4.
theorem OMA.solution : type_of% @OMA.S_mo_173052.main :=
  ⟨fun t x z => if t then if z then if x then 3 / 10 else 7 / 10 else 0
    else if x then 1 / 4 else if z then 1 / 2 else 0, by decide +kernel⟩
