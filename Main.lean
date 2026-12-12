import AdventOfCode2026
import AdventOfCode2026.Solutions.Day02
import AdventOfCode2026.Solutions.Day03

open AdventOfCode2026 AdventOfCode2026.Solutions

private def solutions : List (Nat × Solution) :=
  [(1, Day01.solution), (2, Day02.solution), (3, Day03.solution)]

private def runDay (day : Nat) (solution : Solution) : IO Unit := do
  let lines ← readInputLines day
  let input ← IO.ofExcept (solution.parse lines.toList)
  let first := solution.formatOutput (solution.part1.solve input)
  let second :=
    match solution.part2 with
    | some part => solution.formatOutput (part.solve input)
    | none => "<not yet solved>"
  IO.println s!"First Part: {first}"
  IO.println s!"Second Part: {second}"

def main (args : List String) : IO UInt32 := do
  let [name] := args |
    do
      IO.eprintln "Usage: advent_of_code <dayXX>"
      return 1
  let some (day, solution) := solutions.find? (fun entry => dayName entry.1 == name) |
    do
      IO.eprintln s!"No solution registered for {name}"
      return 1
  runDay day solution
  return 0
