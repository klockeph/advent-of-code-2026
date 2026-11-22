namespace AdventOfCode2026

def dayName (day : Nat) : String :=
  if day < 10 then s!"day0{day}" else s!"day{day}"

/-- Reads `input/dayXX/input.txt` relative to the working directory, preserving blank lines. -/
def readInputLines (day : Nat) : IO (Array String) := do
  let inputDir : System.FilePath := "input"
  IO.FS.lines (inputDir / dayName day / "input.txt")

end AdventOfCode2026
