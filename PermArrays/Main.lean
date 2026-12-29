module

public import PermArrays.Records
public import PermArrays.Obstruction

/-!
# Permutation arrays at distance n - 1

`Families` proves the four bounds over finite fields and passes to prime powers.
`Records` specializes six of these bounds and also imports the two exceptional
prime tables. `Obstruction` proves the conditional incidence bounds separately.

The +13 proofs use `RationalMaster` to project homogeneous points along two
directions. `R3Plus13` and `R4Plus13` supply the cleared polynomial identities.
For smaller fields, `PrimeTables` and the five `Field` modules check the
directed secants of the plans using modular arithmetic.
-/
