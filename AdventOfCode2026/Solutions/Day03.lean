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

private def countFrom (trees : List TreePos) (topLeft : TreePos) : Nat :=
  trees.countP fun topRight =>
    let side := topRight.x - topLeft.x
    topRight.y = topLeft.y ∧ IsSquareAt trees topLeft side

def SolvePart1 (input : Day03Input) : Int :=
  (input.val.map (countFrom input.val)).sum

end Spec

section Implementation

private abbrev RowIndex := Std.HashMap Nat (Std.HashSet Nat)

private def insertTree (rows : RowIndex) (tree : TreePos) : RowIndex :=
  rows.alter tree.y fun columns => some ((columns.getD {}).insert tree.x)

private def indexRows (trees : List TreePos) : RowIndex :=
  trees.foldl insertTree {}

private def closesSquare (rows : RowIndex) (y left right : Nat) : Bool :=
  let bottom := y + (right - left)
  left < right && rows[bottom]?.any (fun columns => columns.contains left && columns.contains right)

def solve1 (input : Day03Input) : Int :=
  let rows := indexRows input.val
  let countTopEdge (y left : Nat) (count : Int) (right : Nat) :=
    if closesSquare rows y left right then count + 1 else count
  rows.fold (fun count y columns =>
    columns.fold (fun count left => columns.fold (countTopEdge y left) count) count) 0

end Implementation

section Correctness

private theorem lookup_insertTree (rows : RowIndex) (tree query : TreePos) :
    (insertTree rows tree)[query.y]?.any (·.contains query.x) ↔
      query = tree ∨ rows[query.y]?.any (·.contains query.x) := by
  obtain ⟨x, y⟩ := tree
  obtain ⟨column, row⟩ := query
  rw [insertTree, Std.HashMap.getElem?_alter]
  by_cases h : y = row
  · subst y
    cases rows[row]? <;> simp [Option.any, Std.HashSet.contains_insert] <;> grind
  · simp [h, Ne.symm h]

private theorem lookup_indexRows (trees : List TreePos) (query : TreePos) :
    (indexRows trees)[query.y]?.any (·.contains query.x) ↔ query ∈ trees := by
  have lookup_fold (rows : RowIndex) :
      (trees.foldl insertTree rows)[query.y]?.any (·.contains query.x) ↔
        query ∈ trees ∨ rows[query.y]?.any (·.contains query.x) := by
    induction trees generalizing rows with
    | nil => simp
    | cons tree rest ih =>
      rw [List.foldl_cons, ih, lookup_insertTree]
      simp [List.mem_cons, or_assoc, or_left_comm]
  simpa [indexRows, Option.any] using lookup_fold ({} : RowIndex)

private def rowTrees (row : Nat × Std.HashSet Nat) : List TreePos :=
  row.2.toList.map fun x => { x := x, y := row.1 }

private theorem mem_rowTrees (row : Nat × Std.HashSet Nat) (tree : TreePos) :
    tree ∈ rowTrees row ↔ tree.y = row.1 ∧ row.2.contains tree.x := by
  obtain ⟨x, y⟩ := tree
  simp only [rowTrees, List.mem_map, TreePos.mk.injEq, Std.HashSet.mem_toList,
    Std.HashSet.mem_iff_contains]
  constructor
  · rintro ⟨column, hColumn, rfl, hRow⟩
    exact ⟨hRow.symm, hColumn⟩
  · rintro ⟨rfl, hColumn⟩
    exact ⟨x, hColumn, rfl, rfl⟩

private theorem nodup_rowTrees (row : Nat × Std.HashSet Nat) : (rowTrees row).Nodup := by
  unfold rowTrees List.Nodup
  rw [List.pairwise_map]
  apply (Std.HashSet.distinct_toList (m := row.2)).imp
  intro a b hDifferent hEqual
  have h : a = b := congrArg TreePos.x hEqual
  subst b
  simp at hDifferent

private theorem rowTrees_perm_filter (input : Day03Input) (row : Nat × Std.HashSet Nat)
    (hRow : row ∈ (indexRows input.val).toList) :
    (rowTrees row).Perm (input.val.filter fun tree => tree.y == row.1) := by
  have hLookup := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hRow
  apply (List.perm_ext_iff_of_nodup (nodup_rowTrees row)
    (List.Nodup.sublist List.filter_sublist input.property)).mpr
  intro tree
  rw [mem_rowTrees, List.mem_filter, beq_iff_eq]
  by_cases h : tree.y = row.1
  · have hTree := lookup_indexRows input.val tree
    rw [h, hLookup] at hTree
    simp [h, Option.any] at hTree ⊢
    exact hTree
  · simp [h]

private theorem indexedTrees_perm (input : Day03Input) :
    ((indexRows input.val).toList.flatMap rowTrees).Perm input.val := by
  apply (List.perm_ext_iff_of_nodup ?_ input.property).mpr
  · intro tree
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨row, hRow, hTree⟩
      exact (List.mem_filter.mp ((rowTrees_perm_filter input row hRow).mem_iff.mp hTree)).1
    · intro hTree
      have hFound := (lookup_indexRows input.val tree).mpr hTree
      cases hRow : (indexRows input.val)[tree.y]? with
      | none => simp [hRow, Option.any] at hFound
      | some columns =>
        refine ⟨(tree.y, columns), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hRow, ?_⟩
        exact (mem_rowTrees _ tree).mpr ⟨rfl, by simpa [hRow, Option.any] using hFound⟩
  · unfold List.Nodup
    rw [List.pairwise_flatMap]
    refine ⟨fun row _ => nodup_rowTrees row, ?_⟩
    apply (Std.HashMap.distinct_keys_toList (m := indexRows input.val)).imp
    intro row otherRow hDifferent tree hTree otherTree hOtherTree hEqual
    subst otherTree
    have hSame := ((mem_rowTrees row tree).mp hTree).1.symm.trans
      ((mem_rowTrees otherRow tree).mp hOtherTree).1
    simp [hSame] at hDifferent

private theorem lookup_both (trees : List TreePos) (row left right : Nat) :
    (indexRows trees)[row]?.any (fun columns => columns.contains left && columns.contains right) ↔
      ({ x := left, y := row } : TreePos) ∈ trees ∧
      ({ x := right, y := row } : TreePos) ∈ trees := by
  rw [← lookup_indexRows trees { x := left, y := row },
    ← lookup_indexRows trees { x := right, y := row }]
  change (indexRows trees)[row]?.any _ = true ↔
    (indexRows trees)[row]?.any (·.contains left) = true ∧
    (indexRows trees)[row]?.any (·.contains right) = true
  cases (indexRows trees)[row]? <;> simp [Option.any]

private theorem closesSquare_iff (trees : List TreePos) (topLeft topRight : TreePos)
    (hLeft : topLeft ∈ trees) (hRight : topRight ∈ trees) (hRow : topRight.y = topLeft.y) :
    closesSquare (indexRows trees) topLeft.y topLeft.x topRight.x ↔
      Spec.IsSquareAt trees topLeft (topRight.x - topLeft.x) := by
  obtain ⟨left, y⟩ := topLeft
  obtain ⟨right, row⟩ := topRight
  cases hRow
  simp only [closesSquare, Bool.and_eq_true, decide_eq_true_eq, lookup_both,
    Spec.IsSquareAt, Nat.sub_pos_iff_lt]
  by_cases h : left < right
  · simp [h, hLeft, hRight, Nat.add_sub_of_le (Nat.le_of_lt h)]
  · simp [h]

private theorem count_in_row (input : Day03Input) (row : Nat × Std.HashSet Nat) (left : Nat)
    (hRow : row ∈ (indexRows input.val).toList) (hLeft : left ∈ row.2.toList) :
    row.2.toList.countP (closesSquare (indexRows input.val) row.1 left) =
      Spec.countFrom input.val { x := left, y := row.1 } := by
  let topLeft : TreePos := { x := left, y := row.1 }
  have hPerm := rowTrees_perm_filter input row hRow
  have hLeftTree : topLeft ∈ input.val := by
    exact (List.mem_filter.mp (hPerm.mem_iff.mp (List.mem_map.mpr ⟨left, hLeft, rfl⟩))).1
  calc
    _ = (rowTrees row).countP (fun tree => closesSquare (indexRows input.val) row.1 left tree.x) := by
      simp [rowTrees, Function.comp_def]
    _ = (input.val.filter fun tree => tree.y == row.1).countP
        (fun tree => Spec.IsSquareAt input.val topLeft (tree.x - left)) := by
      apply hPerm.countP_congr
      intro tree hTree
      obtain ⟨hInInput, hSameRow⟩ := List.mem_filter.mp (hPerm.mem_iff.mp hTree)
      apply Bool.eq_iff_iff.mpr
      simpa only [topLeft, decide_eq_true_eq] using
        closesSquare_iff input.val topLeft tree hLeftTree hInInput (beq_iff_eq.mp hSameRow)
    _ = _ := by
      unfold Spec.countFrom
      rw [List.countP_filter]
      apply List.countP_congr
      intro tree _
      simp [topLeft, and_comm]

private theorem foldl_countP_int (items : List α) (p : α → Bool) (count : Int) :
    items.foldl (fun acc item => if p item then acc + 1 else acc) count =
      count + (items.countP p : Int) := by
  induction items generalizing count with
  | nil => simp
  | cons item rest ih =>
    rw [List.foldl_cons, ih, List.countP_cons]
    cases p item <;> simp <;> omega

theorem solve1_correct (input : Day03Input) : solve1 input = Spec.SolvePart1 input := by
  let rows := indexRows input.val
  let weight := Spec.countFrom input.val
  have hFold : solve1 input = (rows.toList.flatMap rowTrees).foldl
      (fun count tree => count + (weight tree : Int)) 0 := by
    unfold solve1
    rw [List.foldl_flatMap, Std.HashMap.fold_eq_foldl_toList]
    apply List.foldl_rel (r := Eq) rfl
    intro row hRow count otherCount hCount
    subst otherCount
    simp only [Std.HashSet.fold_eq_foldl_toList, rowTrees, List.foldl_map]
    apply List.foldl_rel (r := Eq) rfl
    intro left hLeft acc otherAcc hAcc
    subst otherAcc
    rw [foldl_countP_int, count_in_row input row left hRow hLeft]
  rw [hFold, (indexedTrees_perm input).foldl_eq' (fun _ _ _ _ _ => by omega)]
  unfold Spec.SolvePart1
  rw [List.sum_eq_foldl, List.foldl_map]
  exact List.foldl_hom (fun n : Nat => (n : Int)) (fun _ _ => by simp [weight])

end Correctness

def solution : Solution where
  Input := Day03Input
  Output := Int
  parse := parseInput
  part1 := { solve := solve1, spec := Spec.SolvePart1, correct := solve1_correct }
  formatOutput := toString

end AdventOfCode2026.Solutions.Day03
