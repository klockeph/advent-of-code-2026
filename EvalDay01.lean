/-
import AdventOfCode2026

open AdventOfCode2026 AdventOfCode2026.Solutions.Day01

-- From the repository root, run `lake env lean EvalDay01.lean`.
#eval do
  let lines ← readInputLines 1
  let rotations ← IO.ofExcept (solution.parse lines.toList)
  let start ← IO.monoNanosNow
  let password := Spec.clickPassword rotations
  let finish ← IO.monoNanosNow
  IO.println s!"Spec.clickPassword = {password} ({(finish - start) / 1000} µs)"

#eval do
  let lines ← readInputLines 1
  let rotations ← IO.ofExcept (solution.parse lines.toList)
  let start ← IO.monoNanosNow
  let password := solvePart2 rotations
  let finish ← IO.monoNanosNow
  IO.println s!"solvePart2 = {password} ({(finish - start) / 1000} µs)"

-/
