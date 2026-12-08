namespace AdventOfCode2026

/-- A total or partial reference implementation, or a predicate describing valid outputs. -/
inductive PartSpec (Input Output : Type) where
  | executable (run : Input → Output)
  | partialExecutable (run : Input → Option Output)
  | predicate (valid : Input → Output → Prop)

instance : Coe (Input → Output) (PartSpec Input Output) where
  coe := PartSpec.executable

instance : Coe (Input → Output → Prop) (PartSpec Input Output) where
  coe := PartSpec.predicate

/-- Whether the specification accepts the given output for this input. -/
def PartSpec.holds (spec : PartSpec Input Output) (input : Input) (output : Output) : Prop :=
  match spec with
  | .executable run => output = run input
  | .partialExecutable run =>
    run input = some output /- We enforce that the partial spec actually always has a value here -/
  | .predicate valid => valid input output

/-- A solver whose output satisfies its specification for every input. For a partial
    reference, correctness also proves that the reference returns a value on every input. -/
structure VerifiedPart (Input Output : Type) where
  solve : Input → Output
  spec : PartSpec Input Output
  correct : ∀ input, spec.holds input (solve input)

/-- A day's parser, verified parts, and output formatting for the command line. -/
structure Solution where
  Input : Type
  Output : Type
  parse : List String → Except String Input
  part1 : VerifiedPart Input Output
  part2 : Option (VerifiedPart Input Output) := none
  formatOutput : Output → String

end AdventOfCode2026
