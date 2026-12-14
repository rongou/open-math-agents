import OMAReductions.R_oeis_a054860_R1_H2_R1
import Mathlib

/-
  Every even m with 4246 < m ≤ 4396 is a sum of two primes.
  The leftover is every even m with 4396 < m ≤ 4*10^18.
-/

namespace OMA.R_oeis_a054860_R1_H2_R1_H2_R1

private theorem exists_4247 (he : Even 4247) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4247 :=
  absurd he (by decide)
private theorem exists_4248 (he : Even 4248) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4248 :=
  ⟨5, 4243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4249 (he : Even 4249) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4249 :=
  absurd he (by decide)
private theorem exists_4250 (he : Even 4250) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4250 :=
  ⟨7, 4243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4251 (he : Even 4251) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4251 :=
  absurd he (by decide)
private theorem exists_4252 (he : Even 4252) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4252 :=
  ⟨11, 4241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4253 (he : Even 4253) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4253 :=
  absurd he (by decide)
private theorem exists_4254 (he : Even 4254) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4254 :=
  ⟨11, 4243, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4255 (he : Even 4255) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4255 :=
  absurd he (by decide)
private theorem exists_4256 (he : Even 4256) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4256 :=
  ⟨3, 4253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4257 (he : Even 4257) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4257 :=
  absurd he (by decide)
private theorem exists_4258 (he : Even 4258) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4258 :=
  ⟨5, 4253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4259 (he : Even 4259) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4259 :=
  absurd he (by decide)
private theorem exists_4260 (he : Even 4260) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4260 :=
  ⟨7, 4253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4261 (he : Even 4261) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4261 :=
  absurd he (by decide)
private theorem exists_4262 (he : Even 4262) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4262 :=
  ⟨3, 4259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4263 (he : Even 4263) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4263 :=
  absurd he (by decide)
private theorem exists_4264 (he : Even 4264) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4264 :=
  ⟨3, 4261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4265 (he : Even 4265) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4265 :=
  absurd he (by decide)
private theorem exists_4266 (he : Even 4266) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4266 :=
  ⟨5, 4261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4267 (he : Even 4267) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4267 :=
  absurd he (by decide)
private theorem exists_4268 (he : Even 4268) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4268 :=
  ⟨7, 4261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4269 (he : Even 4269) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4269 :=
  absurd he (by decide)
private theorem exists_4270 (he : Even 4270) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4270 :=
  ⟨11, 4259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4271 (he : Even 4271) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4271 :=
  absurd he (by decide)
private theorem exists_4272 (he : Even 4272) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4272 :=
  ⟨11, 4261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4273 (he : Even 4273) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4273 :=
  absurd he (by decide)
private theorem exists_4274 (he : Even 4274) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4274 :=
  ⟨3, 4271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4275 (he : Even 4275) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4275 :=
  absurd he (by decide)
private theorem exists_4276 (he : Even 4276) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4276 :=
  ⟨3, 4273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4277 (he : Even 4277) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4277 :=
  absurd he (by decide)
private theorem exists_4278 (he : Even 4278) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4278 :=
  ⟨5, 4273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4279 (he : Even 4279) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4279 :=
  absurd he (by decide)
private theorem exists_4280 (he : Even 4280) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4280 :=
  ⟨7, 4273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4281 (he : Even 4281) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4281 :=
  absurd he (by decide)
private theorem exists_4282 (he : Even 4282) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4282 :=
  ⟨11, 4271, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4283 (he : Even 4283) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4283 :=
  absurd he (by decide)
private theorem exists_4284 (he : Even 4284) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4284 :=
  ⟨11, 4273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4285 (he : Even 4285) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4285 :=
  absurd he (by decide)
private theorem exists_4286 (he : Even 4286) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4286 :=
  ⟨3, 4283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4287 (he : Even 4287) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4287 :=
  absurd he (by decide)
private theorem exists_4288 (he : Even 4288) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4288 :=
  ⟨5, 4283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4289 (he : Even 4289) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4289 :=
  absurd he (by decide)
private theorem exists_4290 (he : Even 4290) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4290 :=
  ⟨7, 4283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4291 (he : Even 4291) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4291 :=
  absurd he (by decide)
private theorem exists_4292 (he : Even 4292) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4292 :=
  ⟨3, 4289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4293 (he : Even 4293) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4293 :=
  absurd he (by decide)
private theorem exists_4294 (he : Even 4294) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4294 :=
  ⟨5, 4289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4295 (he : Even 4295) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4295 :=
  absurd he (by decide)
private theorem exists_4296 (he : Even 4296) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4296 :=
  ⟨7, 4289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4297 (he : Even 4297) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4297 :=
  absurd he (by decide)
private theorem exists_4298 (he : Even 4298) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4298 :=
  ⟨37, 4261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4299 (he : Even 4299) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4299 :=
  absurd he (by decide)
private theorem exists_4300 (he : Even 4300) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4300 :=
  ⟨3, 4297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4301 (he : Even 4301) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4301 :=
  absurd he (by decide)
private theorem exists_4302 (he : Even 4302) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4302 :=
  ⟨5, 4297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4303 (he : Even 4303) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4303 :=
  absurd he (by decide)
private theorem exists_4304 (he : Even 4304) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4304 :=
  ⟨7, 4297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4305 (he : Even 4305) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4305 :=
  absurd he (by decide)
private theorem exists_4306 (he : Even 4306) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4306 :=
  ⟨17, 4289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4307 (he : Even 4307) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4307 :=
  absurd he (by decide)
private theorem exists_4308 (he : Even 4308) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4308 :=
  ⟨11, 4297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4309 (he : Even 4309) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4309 :=
  absurd he (by decide)
private theorem exists_4310 (he : Even 4310) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4310 :=
  ⟨13, 4297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4311 (he : Even 4311) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4311 :=
  absurd he (by decide)
private theorem exists_4312 (he : Even 4312) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4312 :=
  ⟨23, 4289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4313 (he : Even 4313) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4313 :=
  absurd he (by decide)
private theorem exists_4314 (he : Even 4314) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4314 :=
  ⟨17, 4297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4315 (he : Even 4315) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4315 :=
  absurd he (by decide)
private theorem exists_4316 (he : Even 4316) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4316 :=
  ⟨19, 4297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4317 (he : Even 4317) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4317 :=
  absurd he (by decide)
private theorem exists_4318 (he : Even 4318) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4318 :=
  ⟨29, 4289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4319 (he : Even 4319) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4319 :=
  absurd he (by decide)
private theorem exists_4320 (he : Even 4320) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4320 :=
  ⟨23, 4297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4321 (he : Even 4321) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4321 :=
  absurd he (by decide)
private theorem exists_4322 (he : Even 4322) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4322 :=
  ⟨61, 4261, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4323 (he : Even 4323) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4323 :=
  absurd he (by decide)
private theorem exists_4324 (he : Even 4324) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4324 :=
  ⟨41, 4283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4325 (he : Even 4325) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4325 :=
  absurd he (by decide)
private theorem exists_4326 (he : Even 4326) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4326 :=
  ⟨29, 4297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4327 (he : Even 4327) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4327 :=
  absurd he (by decide)
private theorem exists_4328 (he : Even 4328) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4328 :=
  ⟨31, 4297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4329 (he : Even 4329) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4329 :=
  absurd he (by decide)
private theorem exists_4330 (he : Even 4330) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4330 :=
  ⟨3, 4327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4331 (he : Even 4331) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4331 :=
  absurd he (by decide)
private theorem exists_4332 (he : Even 4332) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4332 :=
  ⟨5, 4327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4333 (he : Even 4333) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4333 :=
  absurd he (by decide)
private theorem exists_4334 (he : Even 4334) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4334 :=
  ⟨7, 4327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4335 (he : Even 4335) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4335 :=
  absurd he (by decide)
private theorem exists_4336 (he : Even 4336) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4336 :=
  ⟨47, 4289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4337 (he : Even 4337) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4337 :=
  absurd he (by decide)
private theorem exists_4338 (he : Even 4338) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4338 :=
  ⟨11, 4327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4339 (he : Even 4339) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4339 :=
  absurd he (by decide)
private theorem exists_4340 (he : Even 4340) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4340 :=
  ⟨3, 4337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4341 (he : Even 4341) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4341 :=
  absurd he (by decide)
private theorem exists_4342 (he : Even 4342) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4342 :=
  ⟨3, 4339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4343 (he : Even 4343) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4343 :=
  absurd he (by decide)
private theorem exists_4344 (he : Even 4344) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4344 :=
  ⟨5, 4339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4345 (he : Even 4345) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4345 :=
  absurd he (by decide)
private theorem exists_4346 (he : Even 4346) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4346 :=
  ⟨7, 4339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4347 (he : Even 4347) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4347 :=
  absurd he (by decide)
private theorem exists_4348 (he : Even 4348) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4348 :=
  ⟨11, 4337, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4349 (he : Even 4349) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4349 :=
  absurd he (by decide)
private theorem exists_4350 (he : Even 4350) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4350 :=
  ⟨11, 4339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4351 (he : Even 4351) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4351 :=
  absurd he (by decide)
private theorem exists_4352 (he : Even 4352) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4352 :=
  ⟨3, 4349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4353 (he : Even 4353) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4353 :=
  absurd he (by decide)
private theorem exists_4354 (he : Even 4354) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4354 :=
  ⟨5, 4349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4355 (he : Even 4355) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4355 :=
  absurd he (by decide)
private theorem exists_4356 (he : Even 4356) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4356 :=
  ⟨7, 4349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4357 (he : Even 4357) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4357 :=
  absurd he (by decide)
private theorem exists_4358 (he : Even 4358) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4358 :=
  ⟨19, 4339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4359 (he : Even 4359) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4359 :=
  absurd he (by decide)
private theorem exists_4360 (he : Even 4360) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4360 :=
  ⟨3, 4357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4361 (he : Even 4361) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4361 :=
  absurd he (by decide)
private theorem exists_4362 (he : Even 4362) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4362 :=
  ⟨5, 4357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4363 (he : Even 4363) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4363 :=
  absurd he (by decide)
private theorem exists_4364 (he : Even 4364) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4364 :=
  ⟨7, 4357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4365 (he : Even 4365) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4365 :=
  absurd he (by decide)
private theorem exists_4366 (he : Even 4366) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4366 :=
  ⟨3, 4363, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4367 (he : Even 4367) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4367 :=
  absurd he (by decide)
private theorem exists_4368 (he : Even 4368) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4368 :=
  ⟨5, 4363, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4369 (he : Even 4369) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4369 :=
  absurd he (by decide)
private theorem exists_4370 (he : Even 4370) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4370 :=
  ⟨7, 4363, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4371 (he : Even 4371) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4371 :=
  absurd he (by decide)
private theorem exists_4372 (he : Even 4372) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4372 :=
  ⟨23, 4349, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4373 (he : Even 4373) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4373 :=
  absurd he (by decide)
private theorem exists_4374 (he : Even 4374) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4374 :=
  ⟨11, 4363, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4375 (he : Even 4375) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4375 :=
  absurd he (by decide)
private theorem exists_4376 (he : Even 4376) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4376 :=
  ⟨3, 4373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4377 (he : Even 4377) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4377 :=
  absurd he (by decide)
private theorem exists_4378 (he : Even 4378) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4378 :=
  ⟨5, 4373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4379 (he : Even 4379) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4379 :=
  absurd he (by decide)
private theorem exists_4380 (he : Even 4380) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4380 :=
  ⟨7, 4373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4381 (he : Even 4381) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4381 :=
  absurd he (by decide)
private theorem exists_4382 (he : Even 4382) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4382 :=
  ⟨19, 4363, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4383 (he : Even 4383) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4383 :=
  absurd he (by decide)
private theorem exists_4384 (he : Even 4384) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4384 :=
  ⟨11, 4373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4385 (he : Even 4385) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4385 :=
  absurd he (by decide)
private theorem exists_4386 (he : Even 4386) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4386 :=
  ⟨13, 4373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4387 (he : Even 4387) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4387 :=
  absurd he (by decide)
private theorem exists_4388 (he : Even 4388) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4388 :=
  ⟨31, 4357, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4389 (he : Even 4389) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4389 :=
  absurd he (by decide)
private theorem exists_4390 (he : Even 4390) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4390 :=
  ⟨17, 4373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4391 (he : Even 4391) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4391 :=
  absurd he (by decide)
private theorem exists_4392 (he : Even 4392) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4392 :=
  ⟨19, 4373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4393 (he : Even 4393) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4393 :=
  absurd he (by decide)
private theorem exists_4394 (he : Even 4394) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4394 :=
  ⟨3, 4391, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4395 (he : Even 4395) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4395 :=
  absurd he (by decide)
private theorem exists_4396 (he : Even 4396) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4396 :=
  ⟨5, 4391, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_4247_4266 (m : ℕ) (hlo : 4247 ≤ m) (hhi : m ≤ 4266) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4247 he
  · exact exists_4248 he
  · exact exists_4249 he
  · exact exists_4250 he
  · exact exists_4251 he
  · exact exists_4252 he
  · exact exists_4253 he
  · exact exists_4254 he
  · exact exists_4255 he
  · exact exists_4256 he
  · exact exists_4257 he
  · exact exists_4258 he
  · exact exists_4259 he
  · exact exists_4260 he
  · exact exists_4261 he
  · exact exists_4262 he
  · exact exists_4263 he
  · exact exists_4264 he
  · exact exists_4265 he
  · exact exists_4266 he
private theorem exists_block_4267_4286 (m : ℕ) (hlo : 4267 ≤ m) (hhi : m ≤ 4286) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4267 he
  · exact exists_4268 he
  · exact exists_4269 he
  · exact exists_4270 he
  · exact exists_4271 he
  · exact exists_4272 he
  · exact exists_4273 he
  · exact exists_4274 he
  · exact exists_4275 he
  · exact exists_4276 he
  · exact exists_4277 he
  · exact exists_4278 he
  · exact exists_4279 he
  · exact exists_4280 he
  · exact exists_4281 he
  · exact exists_4282 he
  · exact exists_4283 he
  · exact exists_4284 he
  · exact exists_4285 he
  · exact exists_4286 he
private theorem exists_block_4287_4306 (m : ℕ) (hlo : 4287 ≤ m) (hhi : m ≤ 4306) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4287 he
  · exact exists_4288 he
  · exact exists_4289 he
  · exact exists_4290 he
  · exact exists_4291 he
  · exact exists_4292 he
  · exact exists_4293 he
  · exact exists_4294 he
  · exact exists_4295 he
  · exact exists_4296 he
  · exact exists_4297 he
  · exact exists_4298 he
  · exact exists_4299 he
  · exact exists_4300 he
  · exact exists_4301 he
  · exact exists_4302 he
  · exact exists_4303 he
  · exact exists_4304 he
  · exact exists_4305 he
  · exact exists_4306 he
private theorem exists_block_4307_4326 (m : ℕ) (hlo : 4307 ≤ m) (hhi : m ≤ 4326) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4307 he
  · exact exists_4308 he
  · exact exists_4309 he
  · exact exists_4310 he
  · exact exists_4311 he
  · exact exists_4312 he
  · exact exists_4313 he
  · exact exists_4314 he
  · exact exists_4315 he
  · exact exists_4316 he
  · exact exists_4317 he
  · exact exists_4318 he
  · exact exists_4319 he
  · exact exists_4320 he
  · exact exists_4321 he
  · exact exists_4322 he
  · exact exists_4323 he
  · exact exists_4324 he
  · exact exists_4325 he
  · exact exists_4326 he
private theorem exists_block_4327_4346 (m : ℕ) (hlo : 4327 ≤ m) (hhi : m ≤ 4346) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4327 he
  · exact exists_4328 he
  · exact exists_4329 he
  · exact exists_4330 he
  · exact exists_4331 he
  · exact exists_4332 he
  · exact exists_4333 he
  · exact exists_4334 he
  · exact exists_4335 he
  · exact exists_4336 he
  · exact exists_4337 he
  · exact exists_4338 he
  · exact exists_4339 he
  · exact exists_4340 he
  · exact exists_4341 he
  · exact exists_4342 he
  · exact exists_4343 he
  · exact exists_4344 he
  · exact exists_4345 he
  · exact exists_4346 he
private theorem exists_block_4347_4366 (m : ℕ) (hlo : 4347 ≤ m) (hhi : m ≤ 4366) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4347 he
  · exact exists_4348 he
  · exact exists_4349 he
  · exact exists_4350 he
  · exact exists_4351 he
  · exact exists_4352 he
  · exact exists_4353 he
  · exact exists_4354 he
  · exact exists_4355 he
  · exact exists_4356 he
  · exact exists_4357 he
  · exact exists_4358 he
  · exact exists_4359 he
  · exact exists_4360 he
  · exact exists_4361 he
  · exact exists_4362 he
  · exact exists_4363 he
  · exact exists_4364 he
  · exact exists_4365 he
  · exact exists_4366 he
private theorem exists_block_4367_4386 (m : ℕ) (hlo : 4367 ≤ m) (hhi : m ≤ 4386) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4367 he
  · exact exists_4368 he
  · exact exists_4369 he
  · exact exists_4370 he
  · exact exists_4371 he
  · exact exists_4372 he
  · exact exists_4373 he
  · exact exists_4374 he
  · exact exists_4375 he
  · exact exists_4376 he
  · exact exists_4377 he
  · exact exists_4378 he
  · exact exists_4379 he
  · exact exists_4380 he
  · exact exists_4381 he
  · exact exists_4382 he
  · exact exists_4383 he
  · exact exists_4384 he
  · exact exists_4385 he
  · exact exists_4386 he
private theorem exists_block_4387_4396 (m : ℕ) (hlo : 4387 ≤ m) (hhi : m ≤ 4396) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  interval_cases m
  · exact exists_4387 he
  · exact exists_4388 he
  · exact exists_4389 he
  · exact exists_4390 he
  · exact exists_4391 he
  · exact exists_4392 he
  · exact exists_4393 he
  · exact exists_4394 he
  · exact exists_4395 he
  · exact exists_4396 he

private theorem exists_of_range (m : ℕ) (hn : 4246 < m) (hN : m ≤ 4396) (he : Even m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m := by
  rcases Nat.lt_or_ge m 4267 with h4267 | h4267
  · exact exists_block_4247_4266 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h4267) he
  rcases Nat.lt_or_ge m 4287 with h4287 | h4287
  · exact exists_block_4267_4286 m h4267 (Nat.lt_succ_iff.mp h4287) he
  rcases Nat.lt_or_ge m 4307 with h4307 | h4307
  · exact exists_block_4287_4306 m h4287 (Nat.lt_succ_iff.mp h4307) he
  rcases Nat.lt_or_ge m 4327 with h4327 | h4327
  · exact exists_block_4307_4326 m h4307 (Nat.lt_succ_iff.mp h4327) he
  rcases Nat.lt_or_ge m 4347 with h4347 | h4347
  · exact exists_block_4327_4346 m h4327 (Nat.lt_succ_iff.mp h4347) he
  rcases Nat.lt_or_ge m 4367 with h4367 | h4367
  · exact exists_block_4347_4366 m h4347 (Nat.lt_succ_iff.mp h4367) he
  rcases Nat.lt_or_ge m 4387 with h4387 | h4387
  · exact exists_block_4367_4386 m h4367 (Nat.lt_succ_iff.mp h4387) he
  exact exists_block_4387_4396 m h4387 hN he

def H1 : Prop :=
  ∀ m : ℕ, 4246 < m → m ≤ 4396 → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

def H2 : Prop :=
  ∀ m : ℕ, 4396 < m → m ≤ 4*10^18 → Even m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = m

theorem H1_holds : H1 := by
  intro m hn hN he
  exact exists_of_range m hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a054860_R1_H2_R1.H2 := by
  intro h1 h2 m hm hM he
  rcases Nat.lt_or_ge 4396 m with h | h
  · exact h2 m h hM he
  · exact h1 m hm h he

end OMA.R_oeis_a054860_R1_H2_R1_H2_R1
