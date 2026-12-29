module

public import PermArrays.Plans

@[expose] public section
namespace PA

private abbrev a3_11 : Fin 11 → ZMod 11 := fun i => match i with
    | 0 => 5 | 1 => 7 | 2 => 9 | 3 => 2
    | 4 => 8 | 5 => 10 | 6 => 0 | 7 => 4
    | 8 => 3 | 9 => 6 | 10 => 1

private abbrev c3_11 : Fin 11 → ZMod 11 := fun i => match i with
    | 0 => 10 | 1 => 1 | 2 => 3 | 3 => 4
    | 4 => 6 | 5 => 0 | 6 => 5 | 7 => 7
    | 8 => 9 | 9 => 2 | 10 => 8

private abbrev e3_11 : Fin 11 → ZMod 11 := fun i => match i with
    | 0 => 0 | 1 => 10 | 2 => 7 | 3 => 9
    | 4 => 1 | 5 => 2 | 6 => 8 | 7 => 5
    | 8 => 3 | 9 => 4 | 10 => 6

theorem small3_11 : HasArray (11 ^ 2 + 3) (11 * (11 ^ 2 - 1) + 11) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  exact Plan.primeWithZero (q := 11) plan3_11 (by decide) a3_11 c3_11 e3_11
    (by decide) (by decide) (by decide) (by decide)

private abbrev a3_13 : Fin 12 → ZMod 13 := fun i => match i with
    | 0 => 1 | 1 => 8 | 2 => 12 | 3 => 4
    | 4 => 5 | 5 => 11 | 6 => 10 | 7 => 7
    | 8 => 6 | 9 => 2 | 10 => 9 | 11 => 3

private abbrev c3_13 : Fin 12 → ZMod 13 := fun i => match i with
    | 0 => 7 | 1 => 5 | 2 => 6 | 3 => 3
    | 4 => 10 | 5 => 9 | 6 => 2 | 7 => 1
    | 8 => 0 | 9 => 8 | 10 => 4 | 11 => 12

private abbrev e3_13 : Fin 12 → ZMod 13 := fun i => match i with
    | 0 => 9 | 1 => 6 | 2 => 2 | 3 => 3
    | 4 => 12 | 5 => 11 | 6 => 1 | 7 => 7
    | 8 => 4 | 9 => 0 | 10 => 8 | 11 => 10

theorem small3_13 : HasArray (13 ^ 2 + 3) (13 * (13 ^ 2 - 1) + 12) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact Plan.prime (q := 13) plan3_13 (by decide) a3_13 c3_13 e3_13
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a3_17 : Fin 13 → ZMod 17 := fun i => match i with
    | 0 => 13 | 1 => 6 | 2 => 11 | 3 => 2
    | 4 => 15 | 5 => 14 | 6 => 16 | 7 => 10
    | 8 => 7 | 9 => 4 | 10 => 12 | 11 => 9
    | 12 => 8

private abbrev c3_17 : Fin 13 → ZMod 17 := fun i => match i with
    | 0 => 14 | 1 => 11 | 2 => 13 | 3 => 4
    | 4 => 0 | 5 => 5 | 6 => 15 | 7 => 9
    | 8 => 2 | 9 => 16 | 10 => 8 | 11 => 1
    | 12 => 7

private abbrev e3_17 : Fin 13 → ZMod 17 := fun i => match i with
    | 0 => 12 | 1 => 7 | 2 => 11 | 3 => 10
    | 4 => 4 | 5 => 5 | 6 => 16 | 7 => 3
    | 8 => 1 | 9 => 6 | 10 => 8 | 11 => 13
    | 12 => 0

theorem small3_17 : HasArray (17 ^ 2 + 3) (17 * (17 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact Plan.prime (q := 17) plan3_17 (by decide) a3_17 c3_17 e3_17
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a3_19 : Fin 13 → ZMod 19 := fun i => match i with
    | 0 => 17 | 1 => 18 | 2 => 15 | 3 => 3
    | 4 => 11 | 5 => 12 | 6 => 4 | 7 => 6
    | 8 => 1 | 9 => 7 | 10 => 10 | 11 => 8
    | 12 => 2

private abbrev c3_19 : Fin 13 → ZMod 19 := fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 9 | 3 => 7
    | 4 => 17 | 5 => 13 | 6 => 4 | 7 => 16
    | 8 => 18 | 9 => 1 | 10 => 12 | 11 => 15
    | 12 => 3

private abbrev e3_19 : Fin 13 → ZMod 19 := fun i => match i with
    | 0 => 0 | 1 => 15 | 2 => 2 | 3 => 10
    | 4 => 8 | 5 => 4 | 6 => 1 | 7 => 16
    | 8 => 9 | 9 => 3 | 10 => 14 | 11 => 6
    | 12 => 17

theorem small3_19 : HasArray (19 ^ 2 + 3) (19 * (19 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact Plan.prime (q := 19) plan3_19 (by decide) a3_19 c3_19 e3_19
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a3_23 : Fin 13 → ZMod 23 := fun i => match i with
    | 0 => 12 | 1 => 22 | 2 => 10 | 3 => 9
    | 4 => 14 | 5 => 13 | 6 => 19 | 7 => 21
    | 8 => 7 | 9 => 18 | 10 => 5 | 11 => 1
    | 12 => 11

private abbrev c3_23 : Fin 13 → ZMod 23 := fun i => match i with
    | 0 => 15 | 1 => 12 | 2 => 20 | 3 => 14
    | 4 => 7 | 5 => 4 | 6 => 1 | 7 => 6
    | 8 => 5 | 9 => 10 | 10 => 16 | 11 => 19
    | 12 => 2

private abbrev e3_23 : Fin 13 → ZMod 23 := fun i => match i with
    | 0 => 5 | 1 => 15 | 2 => 4 | 3 => 13
    | 4 => 12 | 5 => 0 | 6 => 11 | 7 => 14
    | 8 => 7 | 9 => 8 | 10 => 17 | 11 => 9
    | 12 => 20

theorem small3_23 : HasArray (23 ^ 2 + 3) (23 * (23 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact Plan.prime (q := 23) plan3_23 (by decide) a3_23 c3_23 e3_23
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a3_29 : Fin 13 → ZMod 29 := fun i => match i with
    | 0 => 17 | 1 => 7 | 2 => 2 | 3 => 23
    | 4 => 6 | 5 => 25 | 6 => 1 | 7 => 11
    | 8 => 12 | 9 => 8 | 10 => 16 | 11 => 21
    | 12 => 3

private abbrev c3_29 : Fin 13 → ZMod 29 := fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 10 | 3 => 20
    | 4 => 27 | 5 => 14 | 6 => 6 | 7 => 8
    | 8 => 15 | 9 => 5 | 10 => 18 | 11 => 24
    | 12 => 3

private abbrev e3_29 : Fin 13 → ZMod 29 := fun i => match i with
    | 0 => 0 | 1 => 7 | 2 => 25 | 3 => 2
    | 4 => 15 | 5 => 9 | 6 => 28 | 7 => 1
    | 8 => 20 | 9 => 27 | 10 => 16 | 11 => 26
    | 12 => 21

theorem small3_29 : HasArray (29 ^ 2 + 3) (29 * (29 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact Plan.prime (q := 29) opt3 (by decide) a3_29 c3_29 e3_29
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a3_31 : Fin 13 → ZMod 31 := fun i => match i with
    | 0 => 12 | 1 => 4 | 2 => 15 | 3 => 18
    | 4 => 14 | 5 => 11 | 6 => 7 | 7 => 16
    | 8 => 13 | 9 => 6 | 10 => 10 | 11 => 26
    | 12 => 21

private abbrev c3_31 : Fin 13 → ZMod 31 := fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 14 | 3 => 25
    | 4 => 29 | 5 => 9 | 6 => 23 | 7 => 2
    | 8 => 22 | 9 => 16 | 10 => 6 | 11 => 19
    | 12 => 3

private abbrev e3_31 : Fin 13 → ZMod 31 := fun i => match i with
    | 0 => 0 | 1 => 4 | 2 => 13 | 3 => 29
    | 4 => 23 | 5 => 20 | 6 => 24 | 7 => 1
    | 8 => 11 | 9 => 6 | 10 => 10 | 11 => 7
    | 12 => 12

theorem small3_31 : HasArray (31 ^ 2 + 3) (31 * (31 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  exact Plan.prime (q := 31) opt3 (by decide) a3_31 c3_31 e3_31
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a3_37 : Fin 13 → ZMod 37 := fun i => match i with
    | 0 => 7 | 1 => 4 | 2 => 34 | 3 => 19
    | 4 => 17 | 5 => 13 | 6 => 9 | 7 => 15
    | 8 => 3 | 9 => 32 | 10 => 33 | 11 => 14
    | 12 => 25

private abbrev c3_37 : Fin 13 → ZMod 37 := fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 34 | 3 => 31
    | 4 => 35 | 5 => 9 | 6 => 14 | 7 => 5
    | 8 => 28 | 9 => 22 | 10 => 12 | 11 => 25
    | 12 => 3

private abbrev e3_37 : Fin 13 → ZMod 37 := fun i => match i with
    | 0 => 0 | 1 => 4 | 2 => 16 | 3 => 35
    | 4 => 29 | 5 => 24 | 6 => 8 | 7 => 1
    | 8 => 13 | 9 => 6 | 10 => 10 | 11 => 7
    | 12 => 12

theorem small3_37 : HasArray (37 ^ 2 + 3) (37 * (37 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact Plan.prime (q := 37) opt3 (by decide) a3_37 c3_37 e3_37
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a3_41 : Fin 13 → ZMod 41 := fun i => match i with
    | 0 => 5 | 1 => 18 | 2 => 39 | 3 => 17
    | 4 => 33 | 5 => 16 | 6 => 21 | 7 => 15
    | 8 => 13 | 9 => 19 | 10 => 24 | 11 => 26
    | 12 => 30

private abbrev c3_41 : Fin 13 → ZMod 41 := fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 38 | 3 => 26
    | 4 => 37 | 5 => 8 | 6 => 33 | 7 => 11
    | 8 => 17 | 9 => 40 | 10 => 16 | 11 => 2
    | 12 => 15

private abbrev e3_41 : Fin 13 → ZMod 41 := fun i => match i with
    | 0 => 0 | 1 => 18 | 2 => 26 | 3 => 16
    | 4 => 10 | 5 => 38 | 6 => 12 | 7 => 1
    | 8 => 9 | 9 => 36 | 10 => 39 | 11 => 3
    | 12 => 24

theorem small3_41 : HasArray (41 ^ 2 + 3) (41 * (41 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  exact Plan.prime (q := 41) opt3 (by decide) a3_41 c3_41 e3_41
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a3_43 : Fin 13 → ZMod 43 := fun i => match i with
    | 0 => 30 | 1 => 3 | 2 => 2 | 3 => 7
    | 4 => 6 | 5 => 8 | 6 => 40 | 7 => 22
    | 8 => 5 | 9 => 17 | 10 => 34 | 11 => 1
    | 12 => 36

private abbrev c3_43 : Fin 13 → ZMod 43 := fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 20 | 3 => 26
    | 4 => 41 | 5 => 13 | 6 => 7 | 7 => 2
    | 8 => 30 | 9 => 38 | 10 => 6 | 11 => 25
    | 12 => 3

private abbrev e3_43 : Fin 13 → ZMod 43 := fun i => match i with
    | 0 => 0 | 1 => 3 | 2 => 41 | 3 => 33
    | 4 => 37 | 5 => 28 | 6 => 29 | 7 => 1
    | 8 => 15 | 9 => 22 | 10 => 8 | 11 => 27
    | 12 => 9

theorem small3_43 : HasArray (43 ^ 2 + 3) (43 * (43 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 43) := ⟨by decide⟩
  exact Plan.prime (q := 43) opt3 (by decide) a3_43 c3_43 e3_43
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a3_47 : Fin 13 → ZMod 47 := fun i => match i with
    | 0 => 33 | 1 => 4 | 2 => 12 | 3 => 40
    | 4 => 7 | 5 => 11 | 6 => 9 | 7 => 24
    | 8 => 35 | 9 => 30 | 10 => 14 | 11 => 20
    | 12 => 37

private abbrev c3_47 : Fin 13 → ZMod 47 := fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 22 | 3 => 19
    | 4 => 45 | 5 => 30 | 6 => 21 | 7 => 2
    | 8 => 17 | 9 => 13 | 10 => 6 | 11 => 27
    | 12 => 3

private abbrev e3_47 : Fin 13 → ZMod 47 := fun i => match i with
    | 0 => 0 | 1 => 4 | 2 => 21 | 3 => 45
    | 4 => 39 | 5 => 15 | 6 => 31 | 7 => 1
    | 8 => 32 | 9 => 6 | 10 => 10 | 11 => 7
    | 12 => 12

theorem small3_47 : HasArray (47 ^ 2 + 3) (47 * (47 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 47) := ⟨by decide⟩
  exact Plan.prime (q := 47) opt3 (by decide) a3_47 c3_47 e3_47
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a3_53 : Fin 13 → ZMod 53 := fun i => match i with
    | 0 => 19 | 1 => 3 | 2 => 2 | 3 => 41
    | 4 => 31 | 5 => 8 | 6 => 9 | 7 => 27
    | 8 => 5 | 9 => 33 | 10 => 15 | 11 => 1
    | 12 => 46

private abbrev c3_53 : Fin 13 → ZMod 53 := fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 25 | 3 => 32
    | 4 => 51 | 5 => 34 | 6 => 16 | 7 => 2
    | 8 => 19 | 9 => 46 | 10 => 6 | 11 => 30
    | 12 => 3

private abbrev e3_53 : Fin 13 → ZMod 53 := fun i => match i with
    | 0 => 0 | 1 => 3 | 2 => 51 | 3 => 41
    | 4 => 47 | 5 => 17 | 6 => 21 | 7 => 1
    | 8 => 36 | 9 => 26 | 10 => 8 | 11 => 32
    | 12 => 9

theorem small3_53 : HasArray (53 ^ 2 + 3) (53 * (53 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 53) := ⟨by decide⟩
  exact Plan.prime (q := 53) opt3 (by decide) a3_53 c3_53 e3_53
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a3_59 : Fin 13 → ZMod 59 := fun i => match i with
    | 0 => 21 | 1 => 3 | 2 => 2 | 3 => 38
    | 4 => 45 | 5 => 8 | 6 => 54 | 7 => 30
    | 8 => 5 | 9 => 40 | 10 => 46 | 11 => 1
    | 12 => 52

private abbrev c3_59 : Fin 13 → ZMod 59 := fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 28 | 3 => 12
    | 4 => 57 | 5 => 38 | 6 => 43 | 7 => 2
    | 8 => 21 | 9 => 39 | 10 => 6 | 11 => 33
    | 12 => 3

private abbrev e3_59 : Fin 13 → ZMod 59 := fun i => match i with
    | 0 => 0 | 1 => 3 | 2 => 57 | 3 => 34
    | 4 => 53 | 5 => 19 | 6 => 32 | 7 => 1
    | 8 => 40 | 9 => 52 | 10 => 8 | 11 => 35
    | 12 => 9

theorem small3_59 : HasArray (59 ^ 2 + 3) (59 * (59 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 59) := ⟨by decide⟩
  exact Plan.prime (q := 59) opt3 (by decide) a3_59 c3_59 e3_59
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a4_17 : Fin 13 → ZMod 17 := fun i => match i with
    | 0 => 7 | 1 => 2 | 2 => 4 | 3 => 9
    | 4 => 5 | 5 => 10 | 6 => 11 | 7 => 15
    | 8 => 6 | 9 => 16 | 10 => 3 | 11 => 13
    | 12 => 14

private abbrev c4_17 : Fin 13 → ZMod 17 := fun i => match i with
    | 0 => 4 | 1 => 7 | 2 => 16 | 3 => 9
    | 4 => 15 | 5 => 3 | 6 => 14 | 7 => 10
    | 8 => 13 | 9 => 5 | 10 => 0 | 11 => 12
    | 12 => 1

private abbrev e4_17 : Fin 13 → ZMod 17 := fun i => match i with
    | 0 => 7 | 1 => 4 | 2 => 5 | 3 => 8
    | 4 => 11 | 5 => 13 | 6 => 6 | 7 => 15
    | 8 => 10 | 9 => 12 | 10 => 0 | 11 => 1
    | 12 => 16

theorem small4_17 : HasArray (17 ^ 2 + 4) (17 * (17 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact Plan.prime (q := 17) opt4 (by decide) a4_17 c4_17 e4_17
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a4_19 : Fin 13 → ZMod 19 := fun i => match i with
    | 0 => 10 | 1 => 16 | 2 => 15 | 3 => 14
    | 4 => 7 | 5 => 5 | 6 => 1 | 7 => 4
    | 8 => 2 | 9 => 17 | 10 => 18 | 11 => 13
    | 12 => 3

private abbrev c4_19 : Fin 13 → ZMod 19 := fun i => match i with
    | 0 => 14 | 1 => 5 | 2 => 12 | 3 => 7
    | 4 => 10 | 5 => 6 | 6 => 16 | 7 => 13
    | 8 => 18 | 9 => 11 | 10 => 0 | 11 => 4
    | 12 => 1

private abbrev e4_19 : Fin 13 → ZMod 19 := fun i => match i with
    | 0 => 18 | 1 => 14 | 2 => 12 | 3 => 5
    | 4 => 9 | 5 => 11 | 6 => 13 | 7 => 8
    | 8 => 7 | 9 => 16 | 10 => 0 | 11 => 1
    | 12 => 17

theorem small4_19 : HasArray (19 ^ 2 + 4) (19 * (19 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact Plan.prime (q := 19) opt4 (by decide) a4_19 c4_19 e4_19
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a4_23 : Fin 13 → ZMod 23 := fun i => match i with
    | 0 => 17 | 1 => 4 | 2 => 3 | 3 => 21
    | 4 => 7 | 5 => 14 | 6 => 13 | 7 => 19
    | 8 => 16 | 9 => 18 | 10 => 1 | 11 => 2
    | 12 => 20

private abbrev c4_23 : Fin 13 → ZMod 23 := fun i => match i with
    | 0 => 2 | 1 => 9 | 2 => 20 | 3 => 4
    | 4 => 19 | 5 => 18 | 6 => 7 | 7 => 14
    | 8 => 22 | 9 => 21 | 10 => 0 | 11 => 5
    | 12 => 1

private abbrev e4_23 : Fin 13 → ZMod 23 := fun i => match i with
    | 0 => 15 | 1 => 9 | 2 => 7 | 3 => 3
    | 4 => 19 | 5 => 22 | 6 => 4 | 7 => 12
    | 8 => 13 | 9 => 10 | 10 => 0 | 11 => 1
    | 12 => 18

theorem small4_23 : HasArray (23 ^ 2 + 4) (23 * (23 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact Plan.prime (q := 23) opt4 (by decide) a4_23 c4_23 e4_23
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a4_29 : Fin 13 → ZMod 29 := fun i => match i with
    | 0 => 27 | 1 => 19 | 2 => 3 | 3 => 16
    | 4 => 15 | 5 => 25 | 6 => 18 | 7 => 5
    | 8 => 2 | 9 => 9 | 10 => 13 | 11 => 17
    | 12 => 8

private abbrev c4_29 : Fin 13 → ZMod 29 := fun i => match i with
    | 0 => 19 | 1 => 15 | 2 => 3 | 3 => 20
    | 4 => 8 | 5 => 14 | 6 => 17 | 7 => 6
    | 8 => 12 | 9 => 22 | 10 => 0 | 11 => 7
    | 12 => 1

private abbrev e4_29 : Fin 13 → ZMod 29 := fun i => match i with
    | 0 => 8 | 1 => 21 | 2 => 25 | 3 => 6
    | 4 => 17 | 5 => 2 | 6 => 7 | 7 => 5
    | 8 => 23 | 9 => 24 | 10 => 0 | 11 => 1
    | 12 => 9

theorem small4_29 : HasArray (29 ^ 2 + 4) (29 * (29 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact Plan.prime (q := 29) opt4 (by decide) a4_29 c4_29 e4_29
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a4_31 : Fin 13 → ZMod 31 := fun i => match i with
    | 0 => 12 | 1 => 25 | 2 => 22 | 3 => 15
    | 4 => 27 | 5 => 16 | 6 => 29 | 7 => 20
    | 8 => 5 | 9 => 3 | 10 => 24 | 11 => 14
    | 12 => 11

private abbrev c4_31 : Fin 13 → ZMod 31 := fun i => match i with
    | 0 => 6 | 1 => 19 | 2 => 3 | 3 => 5
    | 4 => 14 | 5 => 9 | 6 => 23 | 7 => 12
    | 8 => 15 | 9 => 25 | 10 => 0 | 11 => 2
    | 12 => 1

private abbrev e4_31 : Fin 13 → ZMod 31 := fun i => match i with
    | 0 => 27 | 1 => 22 | 2 => 25 | 3 => 15
    | 4 => 26 | 5 => 20 | 6 => 21 | 7 => 6
    | 8 => 10 | 9 => 13 | 10 => 0 | 11 => 1
    | 12 => 3

theorem small4_31 : HasArray (31 ^ 2 + 4) (31 * (31 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  exact Plan.prime (q := 31) opt4 (by decide) a4_31 c4_31 e4_31
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a4_37 : Fin 13 → ZMod 37 := fun i => match i with
    | 0 => 10 | 1 => 26 | 2 => 32 | 3 => 33
    | 4 => 24 | 5 => 25 | 6 => 18 | 7 => 17
    | 8 => 27 | 9 => 2 | 10 => 23 | 11 => 14
    | 12 => 36

private abbrev c4_37 : Fin 13 → ZMod 37 := fun i => match i with
    | 0 => 31 | 1 => 16 | 2 => 6 | 3 => 33
    | 4 => 32 | 5 => 11 | 6 => 15 | 7 => 12
    | 8 => 14 | 9 => 25 | 10 => 0 | 11 => 3
    | 12 => 1

private abbrev e4_37 : Fin 13 → ZMod 37 := fun i => match i with
    | 0 => 9 | 1 => 35 | 2 => 34 | 3 => 29
    | 4 => 33 | 5 => 16 | 6 => 32 | 7 => 4
    | 8 => 31 | 9 => 13 | 10 => 0 | 11 => 1
    | 12 => 2

theorem small4_37 : HasArray (37 ^ 2 + 4) (37 * (37 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  exact Plan.prime (q := 37) opt4 (by decide) a4_37 c4_37 e4_37
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a4_41 : Fin 13 → ZMod 41 := fun i => match i with
    | 0 => 5 | 1 => 31 | 2 => 37 | 3 => 16
    | 4 => 18 | 5 => 33 | 6 => 10 | 7 => 26
    | 8 => 35 | 9 => 2 | 10 => 20 | 11 => 3
    | 12 => 28

private abbrev c4_41 : Fin 13 → ZMod 41 := fun i => match i with
    | 0 => 13 | 1 => 4 | 2 => 6 | 3 => 32
    | 4 => 11 | 5 => 19 | 6 => 27 | 7 => 20
    | 8 => 2 | 9 => 14 | 10 => 0 | 11 => 5
    | 12 => 1

private abbrev e4_41 : Fin 13 → ZMod 41 := fun i => match i with
    | 0 => 10 | 1 => 39 | 2 => 19 | 3 => 23
    | 4 => 15 | 5 => 12 | 6 => 16 | 7 => 4
    | 8 => 35 | 9 => 28 | 10 => 0 | 11 => 1
    | 12 => 2

theorem small4_41 : HasArray (41 ^ 2 + 4) (41 * (41 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  exact Plan.prime (q := 41) opt4 (by decide) a4_41 c4_41 e4_41
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a4_43 : Fin 13 → ZMod 43 := fun i => match i with
    | 0 => 35 | 1 => 37 | 2 => 21 | 3 => 8
    | 4 => 23 | 5 => 22 | 6 => 42 | 7 => 31
    | 8 => 24 | 9 => 2 | 10 => 20 | 11 => 26
    | 12 => 27

private abbrev c4_43 : Fin 13 → ZMod 43 := fun i => match i with
    | 0 => 26 | 1 => 30 | 2 => 27 | 3 => 24
    | 4 => 31 | 5 => 34 | 6 => 4 | 7 => 8
    | 8 => 28 | 9 => 29 | 10 => 0 | 11 => 2
    | 12 => 1

private abbrev e4_43 : Fin 13 → ZMod 43 := fun i => match i with
    | 0 => 32 | 1 => 41 | 2 => 16 | 3 => 5
    | 4 => 18 | 5 => 17 | 6 => 42 | 7 => 4
    | 8 => 37 | 9 => 15 | 10 => 0 | 11 => 1
    | 12 => 2

theorem small4_43 : HasArray (43 ^ 2 + 4) (43 * (43 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 43) := ⟨by decide⟩
  exact Plan.prime (q := 43) opt4 (by decide) a4_43 c4_43 e4_43
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a4_47 : Fin 13 → ZMod 47 := fun i => match i with
    | 0 => 38 | 1 => 8 | 2 => 40 | 3 => 29
    | 4 => 43 | 5 => 19 | 6 => 35 | 7 => 10
    | 8 => 17 | 9 => 2 | 10 => 28 | 11 => 37
    | 12 => 32

private abbrev c4_47 : Fin 13 → ZMod 47 := fun i => match i with
    | 0 => 27 | 1 => 10 | 2 => 37 | 3 => 21
    | 4 => 3 | 5 => 31 | 6 => 25 | 7 => 20
    | 8 => 8 | 9 => 16 | 10 => 0 | 11 => 5
    | 12 => 1

private abbrev e4_47 : Fin 13 → ZMod 47 := fun i => match i with
    | 0 => 35 | 1 => 45 | 2 => 26 | 3 => 42
    | 4 => 37 | 5 => 25 | 6 => 43 | 7 => 4
    | 8 => 41 | 9 => 32 | 10 => 0 | 11 => 1
    | 12 => 2

theorem small4_47 : HasArray (47 ^ 2 + 4) (47 * (47 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 47) := ⟨by decide⟩
  exact Plan.prime (q := 47) opt4 (by decide) a4_47 c4_47 e4_47
    (by decide) (by decide) (by decide) (by decide) (by decide)

private abbrev a4_53 : Fin 13 → ZMod 53 := fun i => match i with
    | 0 => 50 | 1 => 11 | 2 => 3 | 3 => 33
    | 4 => 20 | 5 => 18 | 6 => 26 | 7 => 4
    | 8 => 51 | 9 => 2 | 10 => 48 | 11 => 5
    | 12 => 45

private abbrev c4_53 : Fin 13 → ZMod 53 := fun i => match i with
    | 0 => 45 | 1 => 12 | 2 => 19 | 3 => 10
    | 4 => 50 | 5 => 18 | 6 => 43 | 7 => 15
    | 8 => 9 | 9 => 40 | 10 => 0 | 11 => 3
    | 12 => 1

private abbrev e4_53 : Fin 13 → ZMod 53 := fun i => match i with
    | 0 => 21 | 1 => 46 | 2 => 17 | 3 => 20
    | 4 => 15 | 5 => 6 | 6 => 34 | 7 => 5
    | 8 => 40 | 9 => 27 | 10 => 0 | 11 => 1
    | 12 => 2

theorem small4_53 : HasArray (53 ^ 2 + 4) (53 * (53 ^ 2 - 1) + 13) := by
  let : Fact (Nat.Prime 53) := ⟨by decide⟩
  exact Plan.prime (q := 53) opt4 (by decide) a4_53 c4_53 e4_53
    (by decide) (by decide) (by decide) (by decide) (by decide)

end PA
