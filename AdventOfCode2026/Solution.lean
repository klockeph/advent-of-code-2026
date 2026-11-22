namespace AdventOfCode2026

/-- A solver and its specification, with a proof that they agree for every parsed input. -/
structure VerifiedPart (Input Output : Type) where
  solve : Input → Output
  spec : Input → Output
  correct : ∀ input, solve input = spec input

/-- A day's parser, verified parts, and output formatting for the command line. -/
structure Solution where
  Input : Type
  Output : Type
  parse : List String → Except String Input
  part1 : VerifiedPart Input Output
  part2 : Option (VerifiedPart Input Output) := none
  formatOutput : Output → String

end AdventOfCode2026
