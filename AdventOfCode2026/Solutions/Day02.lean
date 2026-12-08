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

def parseInput (lines : List String) : Except String Day02Input :=
  match lines with
  | [line] => line.toList.mapM toColor
  | _ => throw s!"Invalid input, expected exactly 1 line"

namespace Spec

def next : Color -> Color
  | .red => .orange
  | .orange => .yellow
  | .yellow => .green
  | .green => .blue
  | .blue => .violet
  | .violet => .red

/- go forward until we reach the goal or run out of fuel
   the fuel mechanic is sad, but without it, we would need to prove termination which is not (my) goal of the spec..
 -/
def go_forward_until (current goal : Color) (fuel : Nat) : Option Int :=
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

def IsAnswerPart2 (input : Day02Input) (answer : Int) : Prop :=
  ∃ program : Day02Input,
    input.Perm program ∧
    SolvePart1 program = some answer ∧
    ∀ otherProgram : Day02Input, input.Perm otherProgram →
      ∃ distance : Int, SolvePart1 otherProgram = some distance ∧ distance ≤ answer

end Spec

section Implementation

def Color.to_int : Color → Int
  | .red => 0
  | .orange => 1
  | .yellow => 2
  | .green => 3
  | .blue => 4
  | .violet => 5

def dist (current target : Color) : Int :=
  ((target.to_int + 11 - current.to_int) % 6) + 1

private def runProgram (input : Day02Input) (current : Color) (total : Int) : Color × Int :=
  input.foldl (fun (cur, total_dist) next => (next, total_dist + dist cur next))
    (current, total)

def solve1 (input : Day02Input) : Int :=
  (runProgram input .red 0).snd

private def part2Rank (color : Color) : Int :=
  (6 - color.to_int) % 6

def solve2 (input : Day02Input) : Int :=
  solve1 (input.mergeSort (fun a b => part2Rank a ≤ part2Rank b))

end Implementation

section Correctness

private theorem go_forward_until_eq_dist (current target : Color) :
    Spec.go_forward_until current target 6 = some (dist current target) := by
  cases current <;> cases target <;> decide

private theorem go_forward_max_eq_fold (input : Day02Input) (current : Color) (total : Int) :
    Spec.go_forward_max current input = some ((runProgram input current total).snd - total) := by
  induction input generalizing current total with
  | nil => simp [Spec.go_forward_max, runProgram]
  | cons target rest ih =>
    rw [Spec.go_forward_max, go_forward_until_eq_dist, ih target (total + dist current target)]
    simp [Bind.bind, Option.bind, runProgram]
    omega

theorem solve1_correct (input : Day02Input) : Spec.SolvePart1 input = some (solve1 input) := by
  simpa [Spec.SolvePart1, solve1] using go_forward_max_eq_fold input .red 0

private theorem dist_le_six (current target : Color) : dist current target ≤ 6 := by
  cases current <;> cases target <;> decide

private theorem dist_le_rank_difference (current target : Color) :
    dist current target ≤ 6 + part2Rank current - part2Rank target := by
  cases current <;> cases target <;> decide

private theorem dist_eq_of_rank_le (current target : Color)
    (ordered : part2Rank current ≤ part2Rank target) :
    dist current target = 6 + part2Rank current - part2Rank target := by
  revert ordered
  cases current <;> cases target <;> decide

/-- The rank of any visited color gives an upper bound on the total distance. -/
private theorem runProgram_le_of_mem (input : Day02Input) (current visited : Color) (total : Int)
    (hVisited : visited ∈ current :: input) :
    (runProgram input current total).snd ≤
      total + 6 * (input.length : Int) + part2Rank current - part2Rank visited := by
  induction input generalizing current visited total with
  | nil =>
    simp at hVisited
    subst visited
    simp [runProgram]
  | cons target rest ih =>
    have hStep := dist_le_rank_difference current target
    have hStepSix := dist_le_six current target
    change (runProgram rest target (total + dist current target)).snd ≤ _
    simp only [List.length_cons, Int.natCast_succ]
    rcases List.mem_cons.mp hVisited with hCurrent | hVisited
    · subst visited
      have hTail := ih target target (total + dist current target) (List.mem_cons_self ..)
      omega
    · have hTail := ih target visited (total + dist current target) hVisited
      omega

/-- Along a sorted program, the distance bound from the final color is attained. -/
private theorem runProgram_eq_of_pairwise (input : Day02Input) (current : Color) (total : Int)
    (ordered : (current :: input).Pairwise (fun a b => part2Rank a ≤ part2Rank b)) :
    let result := runProgram input current total
    result.fst ∈ current :: input ∧
      result.snd = total + 6 * (input.length : Int) + part2Rank current - part2Rank result.fst := by
  induction input generalizing current total with
  | nil => simp [runProgram]
  | cons target rest ih =>
    obtain ⟨hFirst, hTailOrdered⟩ := List.pairwise_cons.mp ordered
    have hStep := dist_eq_of_rank_le current target (hFirst target (List.mem_cons_self ..))
    obtain ⟨hLast, hTail⟩ := ih target (total + dist current target) hTailOrdered
    change (runProgram rest target (total + dist current target)).fst ∈ current :: target :: rest ∧
      _
    refine ⟨List.mem_cons_of_mem _ hLast, ?_⟩
    simp only [runProgram, List.foldl_cons, List.length_cons, Int.natCast_succ] at hTail ⊢
    omega

theorem solve2_correct (input : Day02Input) : Spec.IsAnswerPart2 input (solve2 input) := by
  let compare : Color → Color → Bool := fun a b => part2Rank a ≤ part2Rank b
  let sorted := input.mergeSort compare
  have hPerm : input.Perm sorted := (List.mergeSort_perm input compare).symm
  have hOrdered : sorted.Pairwise (fun a b => part2Rank a ≤ part2Rank b) := by
    simpa only [compare, decide_eq_true_eq] using
      List.pairwise_mergeSort (le := compare)
        (fun a b c => by simpa only [compare, decide_eq_true_eq] using
          (Int.le_trans (a := part2Rank a) (b := part2Rank b) (c := part2Rank c)))
        (fun a b => by
          simpa only [compare, Bool.or_eq_true, decide_eq_true_eq] using
            Int.le_total (part2Rank a) (part2Rank b)) input
  have hRedFirst : ∀ c : Color, part2Rank .red ≤ part2Rank c := by
    intro c
    cases c <;> decide
  obtain ⟨hLast, hSortedDistance⟩ :=
    runProgram_eq_of_pairwise sorted .red 0 (List.pairwise_cons.mpr ⟨fun c _ => hRedFirst c, hOrdered⟩)
  refine ⟨sorted, hPerm, solve1_correct sorted, ?_⟩
  intro otherProgram hOtherPerm
  refine ⟨solve1 otherProgram, solve1_correct otherProgram, ?_⟩
  have hSameColors := (hPerm.symm.trans hOtherPerm).cons Color.red
  have hOtherDistance := runProgram_le_of_mem otherProgram .red _ 0 (hSameColors.mem_iff.mp hLast)
  rw [← hOtherPerm.length_eq, hPerm.length_eq] at hOtherDistance
  change (runProgram otherProgram .red 0).snd ≤ (runProgram sorted .red 0).snd
  exact hSortedDistance ▸ hOtherDistance

end Correctness

def solution : Solution where
  Input := Day02Input
  Output := Int
  parse := parseInput
  part1 :=
    { solve := solve1, spec := .partialExecutable Spec.SolvePart1, correct := solve1_correct }
  part2 := some { solve := solve2, spec := Spec.IsAnswerPart2, correct := solve2_correct }
  formatOutput := toString

end AdventOfCode2026.Solutions.Day02
