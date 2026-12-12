import AdventOfCode2026.Solution
import Std

namespace AdventOfCode2026.Solutions.Day03

structure TreePos where
  x : Nat
  y : Nat
  deriving DecidableEq

abbrev Day03Input := { trees : List TreePos // trees.Nodup }

def parseLine (row : Nat) (line : String) : Except String (List TreePos) :=
  line.toList.zipIdx.flatMapM fun (char, column) =>
    match char with
    | '#' => pure [{ x := column, y := row }]
    | '.' => pure []
    | c => throw s!"Unknown Char {c}"

def parseInput (lines : List String) : Except String Day03Input := do
  let trees ← lines.zipIdx.flatMapM fun (line, row) => parseLine row line
  if unique : trees.Nodup then
    pure ⟨trees, unique⟩
  else
    throw "[Unreachable] Duplicate tree positions"

namespace Spec

abbrev IsSquareAt (trees : List TreePos) (topLeft : TreePos) (side : Nat) : Prop :=
  let x := topLeft.x
  let y := topLeft.y
  0 < side ∧
    topLeft ∈ trees ∧
    { x := x + side, y := y } ∈ trees ∧
    { x := x, y := y + side } ∈ trees ∧
    { x := x + side, y := y + side } ∈ trees

def SolvePart1 (input : Day03Input) : Int :=
  let trees := input.val
  (trees.map fun topLeft =>
    trees.countP fun topRight =>
      let side := topRight.x - topLeft.x
      topRight.y = topLeft.y ∧ IsSquareAt trees topLeft side).sum

end Spec

section Implementation

private def indexRows (trees : List TreePos) : Std.HashMap Nat (Std.HashSet Nat) :=
  trees.foldl (fun rows tree =>
    rows.alter tree.y fun columns => some ((columns.getD {}).insert tree.x)) {}

def solve1 (input : Day03Input) : Int :=
  let rows := indexRows input.val
  let countTopEdge (y left : Nat) (count : Int) (right : Nat) :=
    let bottom := y + (right - left)
    if left < right &&
        rows[bottom]?.any (fun columns => columns.contains left && columns.contains right) then
      count + 1
    else
      count
  rows.fold (fun count y columns =>
    columns.fold (fun count left => columns.fold (countTopEdge y left) count) count) 0

end Implementation

section Correctness

theorem solve1_correct (input : Day03Input) : solve1 input = Spec.SolvePart1 input := by
  sorry

end Correctness

def solution : Solution where
  Input := Day03Input
  Output := Int
  parse := parseInput
  part1 := { solve := solve1, spec := Spec.SolvePart1, correct := solve1_correct }
  formatOutput := toString

end AdventOfCode2026.Solutions.Day03
