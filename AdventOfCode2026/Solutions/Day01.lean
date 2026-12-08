import AdventOfCode2026.Solution
import Std

namespace AdventOfCode2026.Solutions.Day01

abbrev Day01Input :=
  { ids : List Int // 3 ≤ ids.eraseDups.length }

def parseInput (lines : List String) : Except String Day01Input := do
  let ids ←
    lines.mapM fun line => do
        match line.trimAscii.toString.toInt? with
        | some id =>
          pure id
        | none =>
          throw s!"Invalid ID: {line}"
  if enough : 3 ≤ ids.eraseDups.length then
    pure ⟨ids, enough⟩
  else
    throw "Expected at least three distinct IDs"

/-- The laws for a Boolean comparison that includes equality.
    Probably Lean already has those (maybe in Mathlib?) -/
class IsTotalOrder {α : Type u} (cmp : α → α → Bool) : Prop where
  trans (a b c : α) : cmp a b = true → cmp b c = true → cmp a c = true
  total (a b : α) : cmp a b = true ∨ cmp b a = true
  antisymm (a b : α) : cmp a b = true → cmp b a = true → a = b

instance : IsTotalOrder ((· ≤ ·) : Nat → Nat → Bool) where
  trans := by simpa using (fun a b c => @Nat.le_trans a b c)
  total := by simpa using Nat.le_total
  antisymm := by simpa using (fun a b => @Nat.le_antisymm a b)

instance : IsTotalOrder ((· ≥ ·) : Nat → Nat → Bool) where
  trans := by simpa using (fun (a b c : Nat) (hab : b ≤ a) (hbc : c ≤ b) => Nat.le_trans hbc hab)
  total := by simpa using (fun a b => Nat.le_total b a)
  antisymm := by
    simpa using (fun (a b : Nat) (hab : b ≤ a) (hba : a ≤ b) => Nat.le_antisymm hba hab)

namespace Spec

def IsAnswerBy (cmp : Nat → Nat → Bool) [IsTotalOrder cmp] (input : Day01Input) (output : Int) :
    Prop :=
  let ids := input.val
  ∃ x y z : Int,
    x ∈ ids ∧
      y ∈ ids ∧
      z ∈ ids ∧
      x ≠ y ∧
      x ≠ z ∧
      y ≠ z ∧
      cmp (ids.count x) (ids.count y) = true ∧
      cmp (ids.count y) (ids.count z) = true ∧
      (∀ a ∈ ids, a ∉ [x, y, z] → cmp (ids.count z) (ids.count a) = true) ∧ output = (x * y * z)

abbrev IsAnswerPart1 :=
  IsAnswerBy (· ≥ ·)

abbrev IsAnswerPart2 :=
  IsAnswerBy (· ≤ ·)

end Spec

section Implementation
end Implementation

private def increment_count (counts : Std.HashMap Int Nat) (id : Int) :=
  counts.alter id (fun previous => some (previous.getD 0 + 1))

private def countIds (ids : List Int) : Std.HashMap Int Nat :=
  ids.foldl increment_count {}

private def sortedCounts (cmp : Nat → Nat → Bool) (ids : List Int) : List (Int × Nat) :=
  (countIds ids).toList.mergeSort (fun a b => cmp a.2 b.2)

def solve (cmp : Nat → Nat → Bool) (input : Day01Input) : Int :=
  match sortedCounts cmp input.val with
  | (x, _) :: (y, _) :: (z, _) :: _ => x * y * z
  | _ => 0

def solve1 :=
  solve (· ≥ ·)

def solve2 :=
  solve (· ≤ ·)

section Correctness

private theorem fold_count_lookup (ids : List Int) (counts : Std.HashMap Int Nat) (key : Int) :
    (ids.foldl increment_count counts)[key]? =
      if key ∈ ids then some (counts.getD key 0 + ids.count key) else counts[key]? := by
  induction ids generalizing counts with
  | nil => simp
  | cons id rest ih =>
    rw [List.foldl_cons, ih]
    by_cases hId : id = key
    · subst id
      by_cases hMem : key ∈ rest
      · simp [increment_count, ← Std.HashMap.getD_eq_getD_getElem?, hMem]
        omega
      · have hZero : rest.count key = 0 := List.count_eq_zero_of_not_mem hMem
        simp [increment_count, ← Std.HashMap.getD_eq_getD_getElem?, hMem, hZero]
    · simp [List.mem_cons, hId, Ne.symm hId, increment_count, Std.HashMap.getElem?_alter,
        Std.HashMap.getD_alter]

private theorem countIds_lookup (ids : List Int) (key : Int) :
    (countIds ids)[key]? = if key ∈ ids then some (ids.count key) else none := by
  simpa [countIds] using fold_count_lookup ids {} key

private theorem mem_sortedCounts (cmp : Nat → Nat → Bool) (ids : List Int) (key : Int) (n : Nat) :
    (key, n) ∈ sortedCounts cmp ids ↔ key ∈ ids ∧ n = ids.count key := by
  rw [sortedCounts, List.mem_mergeSort, Std.HashMap.mem_toList_iff_getElem?_eq_some,
    countIds_lookup]
  by_cases hMem : key ∈ ids <;> simp [hMem, eq_comm]

private theorem sortedCounts_ordered (cmp : Nat → Nat → Bool) [IsTotalOrder cmp] (ids : List Int) :
    (sortedCounts cmp ids).Pairwise (fun a b => cmp a.2 b.2 = true) :=
  List.pairwise_mergeSort (fun a b c => IsTotalOrder.trans (cmp := cmp) a.2 b.2 c.2)
    (fun a b => by simpa only [Bool.or_eq_true] using IsTotalOrder.total (cmp := cmp) a.2 b.2)
    (countIds ids).toList

private theorem eraseDups_nodup (ids : List Int) : ids.eraseDups.Nodup := by
  match ids with
  | [] => simp
  | id :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    constructor
    · simp
    · exact eraseDups_nodup _
termination_by ids.length
decreasing_by simpa using Nat.lt_succ_of_le (List.length_filter_le _ rest)

private theorem sortedCounts_distinct (cmp : Nat → Nat → Bool) (ids : List Int) :
    (sortedCounts cmp ids).Pairwise (fun a b => a.1 ≠ b.1) := by
  have hKeys : (countIds ids).toList.Pairwise (fun a b => a.1 ≠ b.1) := by
    simpa using (Std.HashMap.distinct_keys_toList (m := countIds ids))
  exact hKeys.perm (List.mergeSort_perm _ _).symm (fun h => Ne.symm h)

private theorem sortedCounts_has_three (cmp : Nat → Nat → Bool) (input : Day01Input) :
    ∃ first second third rest, sortedCounts cmp input.val = first :: second :: third :: rest := by
  have hSubset : input.val.eraseDups ⊆ (sortedCounts cmp input.val).map Prod.fst := by
    intro key hKey
    have hEntry :=
      (mem_sortedCounts cmp input.val key (input.val.count key)).mpr
        ⟨List.mem_eraseDups.mp hKey, rfl⟩
    exact List.mem_map.mpr ⟨(key, input.val.count key), hEntry, rfl⟩
  have hLength : 3 ≤ (sortedCounts cmp input.val).length := by
    have hBound := (eraseDups_nodup input.val).length_le_of_subset hSubset
    simpa using Nat.le_trans input.property hBound
  generalize sortedCounts cmp input.val = entries at hLength ⊢
  match entries with
  | first :: second :: third :: rest => exact ⟨first, second, third, rest, rfl⟩
  | [] | [_] | [_, _] => simp at hLength

theorem solve_correct_by (cmp : Nat → Nat → Bool) [IsTotalOrder cmp] (input : Day01Input) :
    Spec.IsAnswerBy cmp input (solve cmp input) := by
  obtain ⟨⟨x, cx⟩, ⟨y, cy⟩, ⟨z, cz⟩, rest, hSorted⟩ := sortedCounts_has_three cmp input
  obtain ⟨hx, hcx⟩ := (mem_sortedCounts cmp input.val x cx).mp (by simp [hSorted])
  obtain ⟨hy, hcy⟩ := (mem_sortedCounts cmp input.val y cy).mp (by simp [hSorted])
  obtain ⟨hz, hcz⟩ := (mem_sortedCounts cmp input.val z cz).mp (by simp [hSorted])
  have hDistinct := sortedCounts_distinct cmp input.val
  rw [hSorted] at hDistinct
  obtain ⟨hxOthers, hDistinctTail⟩ := List.pairwise_cons.mp hDistinct
  have hyOthers := (List.pairwise_cons.mp hDistinctTail).1
  have hxy : x ≠ y := hxOthers (y, cy) (by simp)
  have hxz : x ≠ z := hxOthers (z, cz) (by simp)
  have hyz : y ≠ z := hyOthers (z, cz) (by simp)
  have hOrdered := sortedCounts_ordered cmp input.val
  rw [hSorted] at hOrdered
  obtain ⟨hxOrdered, hOrderedTail⟩ := List.pairwise_cons.mp hOrdered
  obtain ⟨hyOrdered, hOrderedFromZ⟩ := List.pairwise_cons.mp hOrderedTail
  have hzOrdered := (List.pairwise_cons.mp hOrderedFromZ).1
  have hxyCount : cmp (input.val.count x) (input.val.count y) = true := by
    simpa [hcx, hcy] using hxOrdered (y, cy) (by simp)
  have hyzCount : cmp (input.val.count y) (input.val.count z) = true := by
    simpa [hcy, hcz] using hyOrdered (z, cz) (by simp)
  have hOtherCounts :
    ∀ a ∈ input.val, a ∉ [x, y, z] → cmp (input.val.count z) (input.val.count a) = true := by
    intro a ha haOther
    have haSorted := (mem_sortedCounts cmp input.val a (input.val.count a)).mpr ⟨ha, rfl⟩
    have haRest : (a, input.val.count a) ∈ rest := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at haOther
      simpa [hSorted, List.mem_cons, haOther.1, haOther.2.1, haOther.2.2] using haSorted
    simpa [hcz] using hzOrdered (a, input.val.count a) haRest
  simp [solve, hSorted]
  exact ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, hxyCount, hyzCount, hOtherCounts, by simp⟩

theorem solve1_correct (input : Day01Input) : Spec.IsAnswerPart1 input (solve1 input) :=
  solve_correct_by (· ≥ ·) input

theorem solve2_correct (input : Day01Input) : Spec.IsAnswerPart2 input (solve2 input) :=
  solve_correct_by (· ≤ ·) input

end Correctness

def solution : Solution where
  Input := Day01Input
  Output := Int
  parse := parseInput
  part1 := { solve := solve1, spec := Spec.IsAnswerPart1, correct := solve1_correct }
  part2 := some { solve := solve2, spec := Spec.IsAnswerPart2, correct := solve2_correct }
  formatOutput := toString

end AdventOfCode2026.Solutions.Day01
