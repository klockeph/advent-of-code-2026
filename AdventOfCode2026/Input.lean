namespace AdventOfCode2026

/-- Reads `input/dayXX/input.txt` relative to the working directory, preserving blank lines. -/
def readInputLines (day : Nat) : IO (Array String) := do
  let dayNumber := if day < 10 then s!"0{day}" else toString day
  let inputDir : System.FilePath := "input"
  IO.FS.lines (inputDir / s!"day{dayNumber}" / "input.txt")

end AdventOfCode2026
