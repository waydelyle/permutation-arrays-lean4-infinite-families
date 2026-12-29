module

public import PermArrays.Directed

@[expose] public section
namespace PA

namespace plan3_11
def row0 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row1 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 2⟩
def row2 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row3 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 2⟩
def row4 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 1⟩
def row5 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 1⟩
def row6 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 1⟩
def row7 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 1⟩
def row8 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 0⟩
def row9 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 0⟩
def row10 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 0⟩

def rows : Fin 11 → Pattern 3 := fun i => match i with
    | 0 => row0 | 1 => row1 | 2 => row2 | 3 => row3
    | 4 => row4 | 5 => row5 | 6 => row6 | 7 => row7
    | 8 => row8 | 9 => row9 | 10 => row10

def edges : Fin 11 → List (Fin 11) := fun i => match i with
    | 0 => [1, 9] | 1 => [3, 4] | 2 => [5] | 3 => [2, 10]
    | 4 => [0, 10] | 5 => [3, 6] | 6 => [] | 7 => [4, 6]
    | 8 => [2, 9] | 9 => [] | 10 => [1, 7]

end plan3_11

def plan3_11 : Plan 3 11 where
  row := plan3_11.rows
  out := plan3_11.edges
  one := by decide
  cover := by decide

namespace plan3_13
def row0 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row1 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 2⟩
def row2 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row3 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 2⟩
def row4 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 2⟩
def row5 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 1⟩
def row6 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 1⟩
def row7 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 1⟩
def row8 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 1⟩
def row9 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 0⟩
def row10 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 0⟩
def row11 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 0⟩

def rows : Fin 12 → Pattern 3 := fun i => match i with
    | 0 => row0 | 1 => row1 | 2 => row2 | 3 => row3
    | 4 => row4 | 5 => row5 | 6 => row6 | 7 => row7
    | 8 => row8 | 9 => row9 | 10 => row10 | 11 => row11

def edges : Fin 12 → List (Fin 12) := fun i => match i with
    | 0 => [4, 5] | 1 => [0, 11] | 2 => [7, 9] | 3 => [2, 8]
    | 4 => [3, 10] | 5 => [1, 10] | 6 => [2, 11] | 7 => [5, 6]
    | 8 => [4, 9] | 9 => [3] | 10 => [0, 7] | 11 => []

end plan3_13

def plan3_13 : Plan 3 12 where
  row := plan3_13.rows
  out := plan3_13.edges
  one := by decide
  cover := by decide

namespace plan3_16
def row0 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row1 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row2 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 2⟩
def row3 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 2⟩
def row4 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 2⟩
def row5 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 1⟩
def row6 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 1⟩
def row7 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 1⟩
def row8 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 1⟩
def row9 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 0⟩
def row10 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 0⟩
def row11 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 0⟩
def row12 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 0⟩

def rows : Fin 13 → Pattern 3 := fun i => match i with
    | 0 => row0 | 1 => row1 | 2 => row2 | 3 => row3
    | 4 => row4 | 5 => row5 | 6 => row6 | 7 => row7
    | 8 => row8 | 9 => row9 | 10 => row10 | 11 => row11
    | 12 => row12

def edges : Fin 13 → List (Fin 13) := fun i => match i with
    | 0 => [4, 5] | 1 => [3, 7] | 2 => [1, 12] | 3 => [8, 9]
    | 4 => [3, 10] | 5 => [6, 12] | 6 => [0] | 7 => [2, 6]
    | 8 => [4, 11] | 9 => [1, 5] | 10 => [0, 8] | 11 => [2, 10]
    | 12 => [9, 11]

end plan3_16

def plan3_16 : Plan 3 13 where
  row := plan3_16.rows
  out := plan3_16.edges
  one := by decide
  cover := by decide

namespace plan3_17
def row0 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row1 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 2⟩
def row2 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row3 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 2⟩
def row4 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 2⟩
def row5 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 1⟩
def row6 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 1⟩
def row7 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 1⟩
def row8 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 1⟩
def row9 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 0⟩
def row10 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 0⟩
def row11 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 0⟩
def row12 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 0⟩

def rows : Fin 13 → Pattern 3 := fun i => match i with
    | 0 => row0 | 1 => row1 | 2 => row2 | 3 => row3
    | 4 => row4 | 5 => row5 | 6 => row6 | 7 => row7
    | 8 => row8 | 9 => row9 | 10 => row10 | 11 => row11
    | 12 => row12

def edges : Fin 13 → List (Fin 13) := fun i => match i with
    | 0 => [1, 11] | 1 => [5, 12] | 2 => [4, 6] | 3 => [1, 2]
    | 4 => [7, 9] | 5 => [0, 9] | 6 => [3, 11] | 7 => [8, 12]
    | 8 => [4, 5] | 9 => [2, 8] | 10 => [0, 7] | 11 => [10]
    | 12 => [3, 10]

end plan3_17

def plan3_17 : Plan 3 13 where
  row := plan3_17.rows
  out := plan3_17.edges
  one := by decide
  cover := by decide

namespace plan3_19
def row0 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row1 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 2⟩
def row2 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row3 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 2⟩
def row4 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 2⟩
def row5 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 1⟩
def row6 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 1⟩
def row7 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 1⟩
def row8 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 1⟩
def row9 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 0⟩
def row10 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 0⟩
def row11 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 0⟩
def row12 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 0⟩

def rows : Fin 13 → Pattern 3 := fun i => match i with
    | 0 => row0 | 1 => row1 | 2 => row2 | 3 => row3
    | 4 => row4 | 5 => row5 | 6 => row6 | 7 => row7
    | 8 => row8 | 9 => row9 | 10 => row10 | 11 => row11
    | 12 => row12

def edges : Fin 13 → List (Fin 13) := fun i => match i with
    | 0 => [1, 10] | 1 => [3, 5] | 2 => [3, 4] | 3 => [6, 12]
    | 4 => [7, 9] | 5 => [0, 12] | 6 => [2, 10] | 7 => [6, 8]
    | 8 => [4, 5] | 9 => [2, 11] | 10 => [7, 11] | 11 => [0]
    | 12 => [1, 8]

end plan3_19

def plan3_19 : Plan 3 13 where
  row := plan3_19.rows
  out := plan3_19.edges
  one := by decide
  cover := by decide

namespace plan3_23
def row0 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row1 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 2⟩
def row2 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row3 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 2⟩
def row4 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 2⟩
def row5 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 1⟩
def row6 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 1⟩
def row7 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 1⟩
def row8 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 1⟩
def row9 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 0⟩
def row10 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 0⟩
def row11 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 0⟩
def row12 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 0⟩

def rows : Fin 13 → Pattern 3 := fun i => match i with
    | 0 => row0 | 1 => row1 | 2 => row2 | 3 => row3
    | 4 => row4 | 5 => row5 | 6 => row6 | 7 => row7
    | 8 => row8 | 9 => row9 | 10 => row10 | 11 => row11
    | 12 => row12

def edges : Fin 13 → List (Fin 13) := fun i => match i with
    | 0 => [1, 10] | 1 => [3, 5] | 2 => [3, 4] | 3 => [6, 12]
    | 4 => [8, 9] | 5 => [0, 12] | 6 => [2, 7] | 7 => [4, 10]
    | 8 => [5, 7] | 9 => [2, 11] | 10 => [6, 11] | 11 => [0]
    | 12 => [1, 8]

end plan3_23

def plan3_23 : Plan 3 13 where
  row := plan3_23.rows
  out := plan3_23.edges
  one := by decide
  cover := by decide

namespace opt3
def row0 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row1 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 2⟩
def row2 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 1⟩
def row3 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row4 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 1⟩
def row5 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 1⟩
def row6 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 2⟩
def row7 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 2⟩
def row8 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 1⟩
def row9 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 0⟩
def row10 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 0⟩
def row11 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 0⟩
def row12 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 0⟩

def rows : Fin 13 → Pattern 3 := fun i => match i with
    | 0 => row0 | 1 => row1 | 2 => row2 | 3 => row3
    | 4 => row4 | 5 => row5 | 6 => row6 | 7 => row7
    | 8 => row8 | 9 => row9 | 10 => row10 | 11 => row11
    | 12 => row12

def edges : Fin 13 → List (Fin 13) := fun i => match i with
    | 0 => [2, 10] | 1 => [0, 12] | 2 => [1] | 3 => [5, 6]
    | 4 => [3, 11] | 5 => [4, 2] | 6 => [9, 7] | 7 => [0, 8]
    | 8 => [6, 12] | 9 => [3, 8] | 10 => [7, 4] | 11 => [1, 10]
    | 12 => [11, 9]

end opt3

def opt3 : Plan 3 13 where
  row := opt3.rows
  out := opt3.edges
  one := by decide
  cover := by decide

namespace plan3_27
def row0 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row1 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 2⟩
def row2 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 2⟩
def row3 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 2⟩
def row4 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 2⟩
def row5 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 1⟩
def row6 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1),
    by decide, by decide⟩, 1⟩
def row7 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 1⟩
def row8 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0),
    by decide, by decide⟩, 1⟩
def row9 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2),
    by decide, by decide⟩, 0⟩
def row10 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0),
    by decide, by decide⟩, 0⟩
def row11 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 2),
    by decide, by decide⟩, 0⟩
def row12 : Pattern 3 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1),
    by decide, by decide⟩, 0⟩

def rows : Fin 13 → Pattern 3 := fun i => match i with
    | 0 => row0 | 1 => row1 | 2 => row2 | 3 => row3
    | 4 => row4 | 5 => row5 | 6 => row6 | 7 => row7
    | 8 => row8 | 9 => row9 | 10 => row10 | 11 => row11
    | 12 => row12

def edges : Fin 13 → List (Fin 13) := fun i => match i with
    | 0 => [1, 10] | 1 => [3, 5] | 2 => [3, 4] | 3 => [6, 12]
    | 4 => [8, 9] | 5 => [0, 12] | 6 => [2, 7] | 7 => [4, 10]
    | 8 => [5, 7] | 9 => [2, 11] | 10 => [6, 11] | 11 => [0]
    | 12 => [1, 8]

end plan3_27

def plan3_27 : Plan 3 13 where
  row := plan3_27.rows
  out := plan3_27.edges
  one := by decide
  cover := by decide

namespace opt4
def row0 : Pattern 4 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1), (fun i => match i with
    | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2),
    by decide, by decide⟩, 1⟩
def row1 : Pattern 4 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3), (fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 1 | 3 => 3),
    by decide, by decide⟩, 3⟩
def row2 : Pattern 4 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3), (fun i => match i with
    | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3),
    by decide, by decide⟩, 3⟩
def row3 : Pattern 4 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1),
    by decide, by decide⟩, 3⟩
def row4 : Pattern 4 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2), (fun i => match i with
    | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2),
    by decide, by decide⟩, 2⟩
def row5 : Pattern 4 :=
  ⟨⟨(fun i => match i with
    | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0), (fun i => match i with
    | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0),
    by decide, by decide⟩, 2⟩
def row6 : Pattern 4 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 0 | 3 => 3),
    by decide, by decide⟩, 2⟩
def row7 : Pattern 4 :=
  ⟨⟨(fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0), (fun i => match i with
    | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2),
    by decide, by decide⟩, 1⟩
def row8 : Pattern 4 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1), (fun i => match i with
    | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1),
    by decide, by decide⟩, 0⟩
def row9 : Pattern 4 :=
  ⟨⟨(fun i => match i with
    | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2), (fun i => match i with
    | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0),
    by decide, by decide⟩, 0⟩
def row10 : Pattern 4 :=
  ⟨⟨(fun i => match i with
    | 0 => 3 | 1 => 1 | 2 => 0 | 3 => 2), (fun i => match i with
    | 0 => 2 | 1 => 1 | 2 => 3 | 3 => 0),
    by decide, by decide⟩, 1⟩
def row11 : Pattern 4 :=
  ⟨⟨(fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3), (fun i => match i with
    | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3),
    by decide, by decide⟩, 0⟩
def row12 : Pattern 4 :=
  ⟨⟨(fun i => match i with
    | 0 => 2 | 1 => 0 | 2 => 3 | 3 => 1), (fun i => match i with
    | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2),
    by decide, by decide⟩, 3⟩

def rows : Fin 13 → Pattern 4 := fun i => match i with
    | 0 => row0 | 1 => row1 | 2 => row2 | 3 => row3
    | 4 => row4 | 5 => row5 | 6 => row6 | 7 => row7
    | 8 => row8 | 9 => row9 | 10 => row10 | 11 => row11
    | 12 => row12

def edges : Fin 13 → List (Fin 13) := fun i => match i with
    | 0 => [7, 3] | 1 => [2, 5] | 2 => [7, 9, 8] | 3 => [4, 11, 8]
    | 4 => [0, 9, 6] | 5 => [11, 7, 10] | 6 => [11, 12] | 7 => [12, 1]
    | 8 => [0] | 9 => [12, 3, 10] | 10 => [4, 1] | 11 => [1, 9]
    | 12 => [0, 2]

end opt4

def opt4 : Plan 4 13 where
  row := opt4.rows
  out := opt4.edges
  one := by decide
  cover := by decide

end PA
