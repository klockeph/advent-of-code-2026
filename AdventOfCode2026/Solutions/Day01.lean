import AdventOfCode2026.Solution
import Std

namespace AdventOfCode2026.Solutions.Day01

inductive Direction where
  | left
  | right

structure Rotation where
  direction : Direction
  clicks : Nat

abbrev Position := Fin 100

/-- Parse a rotation such as `L12` or `R7`. -/
def parseRotation (line : String) : Except String Rotation := do
  let invalid := "Expected L or R followed by a nonnegative click count"
  let directionChar :: digits := line.toList | throw invalid
  let direction ← match directionChar with
    | 'L' => pure Direction.left
    | 'R' => pure Direction.right
    | _ => throw invalid
  let some clicks := (String.ofList digits).toNat? | throw invalid
  pure ⟨direction, clicks⟩

namespace Spec

private def click (position : Position) (direction : Direction) : Position :=
  have bound := position.isLt
  match direction with
  | .left => if position.val = 0 then 99 else ⟨position.val - 1, by omega⟩
  | .right => if h : position.val = 99 then 0 else ⟨position.val + 1, by omega⟩

private def rotateByClicks (direction : Direction) (position : Position) : Nat → Position
  | 0 => position
  | n + 1 => click (rotateByClicks direction position n) direction

private def endpoints (position : Position) : List Rotation → List Position
  | [] => []
  | rotation :: rest =>
    let next := rotateByClicks rotation.direction position rotation.clicks
    next :: endpoints next rest

/-- Count the endpoints at zero in the click-by-click model of the dial. -/
def password (rotations : List Rotation) : Nat :=
  (endpoints 50 rotations).count 0

private def rotateCountingZero (direction : Direction) (position : Position) : Nat → Position × Nat
  | 0 => (position, 0)
  | n + 1 =>
    let previous := rotateCountingZero direction position n
    let next := click previous.1 direction
    (next, previous.2 + if next.val = 0 then 1 else 0)

private def visitsFrom (position : Position) : List Rotation → Nat
  | [] => 0
  | rotation :: rest =>
    let result := rotateCountingZero rotation.direction position rotation.clicks
    result.2 + visitsFrom result.1 rest

/-- Count every click that lands at zero, including the last click of a rotation. -/
def clickPassword (rotations : List Rotation) : Nat :=
  visitsFrom 50 rotations

end Spec

section Implementation

private def displacement (direction : Direction) (clicks : Nat) : Int :=
  match direction with
  | .left => -(clicks : Int)
  | .right => clicks

private def advance (position : Position) (direction : Direction) (clicks : Nat) : Position :=
  let wrapped := ((position.val : Int) + displacement direction clicks) % 100
  ⟨wrapped.toNat, by omega⟩

private def countStops (position : Position) (count : Nat) : List Rotation → Nat
  | [] => count
  | rotation :: rest =>
    let next := advance position rotation.direction rotation.clicks
    countStops next (count + if next = 0 then 1 else 0) rest

/-- Solve Part 1 in one pass, with one modular update per rotation. -/
def solve (rotations : List Rotation) : Nat :=
  countStops 50 0 rotations

-- Measure progress from zero in the current direction of travel.
private def progress (position : Position) (direction : Direction) : Nat :=
  match direction with
  | .left => if position.val = 0 then 0 else 100 - position.val
  | .right => position.val

private def countVisits (position : Position) (count : Nat) : List Rotation → Nat
  | [] => count
  | rotation :: rest =>
    let next := advance position rotation.direction rotation.clicks
    let visits := (progress position rotation.direction + rotation.clicks) / 100
    countVisits next (count + visits) rest

/-- Solve Part 2 by counting how many times each rotation completes a turn past zero. -/
def solvePart2 (rotations : List Rotation) : Nat :=
  countVisits 50 0 rotations

end Implementation

section Correctness

private theorem click_eq_advance_1 (position : Position) (direction : Direction) :
    Spec.click position direction = advance position direction 1 := by
  apply Fin.ext
  cases direction <;> simp only [Spec.click, advance, displacement] <;>
    split <;> (try dsimp) <;> omega

private theorem advance_val (position : Position) (direction : Direction) (clicks : Nat) :
    ((advance position direction clicks).val : Int) =
      ((position.val : Int) + displacement direction clicks) % 100 := by
  unfold advance
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

private theorem advance_succ (position : Position) (direction : Direction) (clicks : Nat) :
    advance (advance position direction clicks) direction 1 =
      advance position direction (clicks + 1) := by
  have displacement_succ :
      displacement direction (clicks + 1) =
        displacement direction clicks + displacement direction 1 := by
    cases direction <;> simp [displacement] <;> omega
  apply Fin.ext
  change ((((advance position direction clicks).val : Int) + displacement direction 1) % 100).toNat =
    (((position.val : Int) + displacement direction (clicks + 1)) % 100).toNat
  rw [advance_val, Int.emod_add_emod, displacement_succ, Int.add_assoc]

-- Induct on the number of clicks to connect the two dial models.
private theorem rotateByClicks_eq_advance (direction : Direction) (position : Position)
    (clicks : Nat) :
    Spec.rotateByClicks direction position clicks = advance position direction clicks := by
  induction clicks with
  | zero =>
    apply Fin.ext
    cases direction <;> simp only [Spec.rotateByClicks, advance, displacement] <;> omega
  | succ clicks ih =>
    rw [Spec.rotateByClicks, ih, click_eq_advance_1, advance_succ]

-- Generalize the starting position and count so the induction hypothesis applies after a move.
private theorem countStops_correct (rotations : List Rotation) (position : Position) (count : Nat) :
    countStops position count rotations = count + (Spec.endpoints position rotations).count 0 := by
  induction rotations generalizing position count with
  | nil => simp [countStops, Spec.endpoints]
  | cons rotation rest ih =>
    simp only [countStops, Spec.endpoints, rotateByClicks_eq_advance, ih, List.count_cons]
    split <;> simp_all <;> omega

/-- The modular solver agrees with the specification for every list of rotations. -/
theorem solve_correct (rotations : List Rotation) : solve rotations = Spec.password rotations := by
  simp [solve, Spec.password, countStops_correct]

private theorem progress_lt (position : Position) (direction : Direction) :
    progress position direction < 100 := by
  have bound := position.isLt
  cases direction with
  | left => by_cases atZero : position.val = 0 <;> simp [progress, atZero] <;> omega
  | right => exact bound

-- A click either adds one to progress or resets it to zero and records a visit.
private theorem click_progress (position : Position) (direction : Direction) :
    progress (Spec.click position direction) direction +
        (if (Spec.click position direction).val = 0 then 1 else 0) * 100 =
      progress position direction + 1 := by
  have bound := position.isLt
  cases direction with
  | left =>
    by_cases atZero : position.val = 0
    · simp [Spec.click, progress, atZero] <;> decide
    · simp [Spec.click, progress, atZero] <;> split <;> omega
  | right =>
    by_cases atEnd : position.val = 99 <;>
      simp [Spec.click, progress, atEnd] <;> omega

-- Each recorded visit contributes 100 clicks and the final progress is the remainder.
private theorem rotateCountingZero_correct (position : Position) (direction : Direction)
    (clicks : Nat) :
    let result := Spec.rotateCountingZero direction position clicks
    result.1 = advance position direction clicks ∧
      progress result.1 direction + result.2 * 100 = progress position direction + clicks := by
  induction clicks with
  | zero =>
    have endpoint := rotateByClicks_eq_advance direction position 0
    simpa [Spec.rotateCountingZero, Spec.rotateByClicks] using endpoint
  | succ clicks ih =>
    constructor
    · simp only [Spec.rotateCountingZero, ih.1, click_eq_advance_1, advance_succ]
    · have step := click_progress (Spec.rotateCountingZero direction position clicks).1 direction
      have invariant := ih.2
      simp only [Spec.rotateCountingZero, Nat.add_mul]
      omega

private theorem rotateCountingZero_visits (position : Position) (direction : Direction)
    (clicks : Nat) :
    (Spec.rotateCountingZero direction position clicks).2 =
      (progress position direction + clicks) / 100 := by
  have invariant := (rotateCountingZero_correct position direction clicks).2
  have bound := progress_lt (Spec.rotateCountingZero direction position clicks).1 direction
  omega

private theorem countVisits_correct (rotations : List Rotation) (position : Position) (count : Nat) :
    countVisits position count rotations = count + Spec.visitsFrom position rotations := by
  induction rotations generalizing position count with
  | nil => simp [countVisits, Spec.visitsFrom]
  | cons rotation rest ih =>
    simp only [countVisits, Spec.visitsFrom, ih]
    rw [(rotateCountingZero_correct position rotation.direction rotation.clicks).1,
      rotateCountingZero_visits]
    omega

/-- The Part 2 solver counts the same zero visits as the click-by-click specification. -/
theorem solvePart2_correct (rotations : List Rotation) :
    solvePart2 rotations = Spec.clickPassword rotations := by
  simp [solvePart2, Spec.clickPassword, countVisits_correct]

end Correctness

def solution : Solution where
  Input := List Rotation
  Output := Nat
  parse := fun lines => lines.mapM parseRotation
  part1 := { solve := solve, spec := Spec.password, correct := solve_correct }
  part2 := some { solve := solvePart2, spec := Spec.clickPassword, correct := solvePart2_correct }
  formatOutput := toString

end AdventOfCode2026.Solutions.Day01
