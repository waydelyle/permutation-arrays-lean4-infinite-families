module

public import PermArrays.Families

@[expose] public section

theorem M_124_ge_1331 : HasArray 124 1331 := PA.small3_11

theorem M_172_ge_2196 : HasArray 172 2196 := PA.small3_13

theorem M_259_ge_4093 : HasArray 259 4093 :=
  M_q_sq_plus_3_plus_13_prime_pow (q := 16) (by decide +kernel) (by decide)

theorem M_292_ge_4909 : HasArray 292 4909 :=
  M_q_sq_plus_3_plus_13_prime_pow (q := 17) (by decide +kernel) (by decide)

theorem M_364_ge_6853 : HasArray 364 6853 :=
  M_q_sq_plus_3_plus_13_prime_pow (q := 19) (by decide +kernel) (by decide)

theorem M_365_ge_6853 : HasArray 365 6853 :=
  M_q_sq_plus_4_plus_13_prime_pow (q := 19) (by decide +kernel) (by decide)

theorem M_532_ge_12157 : HasArray 532 12157 :=
  M_q_sq_plus_3_plus_13_prime_pow (q := 23) (by decide +kernel) (by decide)

theorem M_533_ge_12157 : HasArray 533 12157 :=
  M_q_sq_plus_4_plus_13_prime_pow (q := 23) (by decide +kernel) (by decide)
