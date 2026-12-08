import AdventOfCode2026.Solution

namespace AdventOfCode2026.Solutions.Day02

inductive Color where
  | red
  | orange
  | yellow
  | green
  | blue
  | violet
  deriving DecidableEq

abbrev Day02Input :=
  List Color

def toColor : (c : Char) → Except String Color
  | 'r' => pure .red
  | 'o' => pure .orange
  | 'y' => pure .yellow
  | 'g' => pure .green
  | 'b' => pure .blue
  | 'v' => pure .violet
  | c => throw s!"Not a valid color {c}"

def parseLine (line : String) : Except String Day02Input :=
  line.toList.mapM toColor

def parseInput (lines : List String) : Except String Day02Input :=
  match lines with
  | [s] => parseLine s
  | _ => throw s!"Invalid input, expected exactly 1 line"

namespace Spec

def next : Color -> Color
  | .red => .orange
  | .orange => .yellow
  | .yellow => .green
  | .green => .blue
  | .blue => .violet
  | .violet => .red

def go_forward_until (current : Color) (goal : Color) (fuel : Nat) : Option Int :=
  match fuel with
  | 0 => none
  | f + 1 =>
    let n := next current
    if n = goal then some 1 else (go_forward_until n goal f).map (· + 1)

def go_forward_max (current : Color) : (instructions : Day02Input) → Option Int
  | [] => some 0
  | (i :: is) => do
    let step ← (go_forward_until current i 6)
    let rest ← (go_forward_max i is)
    step + rest

def SolvePart1 (input : Day02Input) : Option Int :=
  go_forward_max .red input

end Spec

section Implementation

def Color.to_int : Color → Int
  | .red => 0
  | .orange => 1
  | .yellow => 2
  | .green => 3
  | .blue => 4
  | .violet => 5

def dist (current : Color) (target : Color) : Int :=
  ((target.to_int + 11 - current.to_int) % 6) + 1

def solve1 (input : Day02Input) : Int :=
  input.foldl (fun (cur, total_dist) next => (next, total_dist + dist cur next))
      (Color.red, 0) |>.snd

end Implementation

section Correctness

theorem solve1_correct (input : Day02Input) : Spec.SolvePart1 input = some (solve1 input) := by
  sorry

end Correctness

def solution : Solution where
  Input := Day02Input
  Output := Int
  parse := parseInput
  part1 :=
    { solve := solve1, spec := .partialExecutable Spec.SolvePart1, correct := solve1_correct }
  part2 := none
  formatOutput := toString

end AdventOfCode2026.Solutions.Day02
