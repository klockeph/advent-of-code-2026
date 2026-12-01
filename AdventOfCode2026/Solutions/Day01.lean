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

namespace Spec

def IsAnswer (input : Day01Input) (output : Int) : Prop :=
  let ids := input.val
  ∃ x y z : Int,
    x ∈ ids ∧
      y ∈ ids ∧
      z ∈ ids ∧
      x ≠ y ∧
      x ≠ z ∧
      y ≠ z ∧
      ids.count x ≥ ids.count y ∧
      ids.count y ≥ ids.count z ∧
      (∀ a ∈ ids, a ∉ [x, y, z] → ids.count a ≤ ids.count z) ∧ output = (x * y * z)

end Spec

section Implementation
end Implementation

private def increment_count (counts : Std.HashMap Int Nat) (id : Int) :=
  counts.alter id (fun previous => some (previous.getD 0 + 1))

private def countIds (ids : List Int) : Std.HashMap Int Nat :=
  ids.foldl increment_count {}

private def sortedCounts (ids : List Int) : List (Int × Nat) :=
  (countIds ids).toList.mergeSort (fun a b => a.2 ≥ b.2)

def solve (input : Day01Input) : Int :=
  match sortedCounts input.val with
  | (x, _) :: (y, _) :: (z, _) :: _ => x * y * z
  | _ => 0

section Correctness

/- Essentially we say after `ids.foldl increment_count m`, `m` will hold whatever it held for `key` before, plus the occurrances we counted. -/
private theorem fold_count_increment (ids : List Int) (m : Std.HashMap Int Nat) (key : Int) :
    ((ids.foldl increment_count m).getD key 0) = m.getD key 0 + ids.count key := by
  induction ids generalizing m with
  | nil => simp
  | cons hd rest ih =>
    rw [List.foldl_cons, ih]
    by_cases h : key = hd
    · subst h
      simp [increment_count, ← Std.HashMap.getD_eq_getD_getElem?]
      omega
    · simp [increment_count, Std.HashMap.getD_alter, Ne.symm, h]

private theorem count_increment_empty (ids : List Int) (key : Int) :
    (countIds ids).getD key 0 = ids.count key := by
  simpa [countIds] using fold_count_increment ids {} key

private theorem entry_count (ids : List Int) (key : Int) (n : Nat)
    (hEntry : (key, n) ∈ (countIds ids).toList) : n = ids.count key := by
  have hLookup := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hEntry
  calc
    n = (countIds ids).getD key 0 := by simp [Std.HashMap.getD_eq_getD_getElem?, hLookup]
    _ = ids.count key := count_increment_empty ids key

private theorem lookup_unchanged_of_not_mem (ids : List Int) (m : Std.HashMap Int Nat) (key : Int)
    (hAbsent : key ∉ ids) : (ids.foldl increment_count m)[key]? = m[key]? := by
  induction ids generalizing m with
  | nil => rfl
  | cons hd rest ih =>
    simp [List.mem_cons] at hAbsent
    simp [List.foldl_cons, ih (increment_count m hd) hAbsent.2]
    simp [Std.HashMap.getElem?_alter, increment_count, Ne.symm hAbsent.1]

private theorem ids_preserved (ids : List Int) (key : Int) :
    key ∈ ids ↔ ∃ count, (key, count) ∈ (countIds ids).toList := by
  constructor
  · intro hMem
    have hPos := List.count_pos_iff.mpr hMem
    have hCount := count_increment_empty ids key
    rw [Std.HashMap.getD_eq_getD_getElem?] at hCount
    cases hLookup : (countIds ids)[key]? with
    | none =>
      simp [hLookup] at hCount
      omega
    | some n => simp [hLookup]
  · intro hFold
    obtain ⟨n, hEntry⟩ := hFold
    have hSome := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp hEntry
    by_cases hMem : key ∈ ids
    · exact hMem
    · unfold countIds at hSome
      rw [lookup_unchanged_of_not_mem ids {} key hMem] at hSome
      simp at hSome

private theorem mem_sortedCounts (ids : List Int) (entry : Int × Nat) :
    entry ∈ sortedCounts ids ↔ entry ∈ (countIds ids).toList := by simp [sortedCounts]

private theorem sortedCounts_distinct (ids : List Int) :
    (sortedCounts ids).Pairwise (fun a b => a.1 ≠ b.1) := by
  have hKeys : (countIds ids).toList.Pairwise (fun a b => a.1 ≠ b.1) := by
    simpa using (Std.HashMap.distinct_keys_toList (m := countIds ids))
  exact hKeys.perm (List.mergeSort_perm _ _).symm (fun h => Ne.symm h)

private theorem sortedCounts_ordered (ids : List Int) :
    (sortedCounts ids).Pairwise (fun a b => a.2 ≥ b.2) := by
  simpa [sortedCounts] using
    (List.pairwise_mergeSort (le := fun (a b : Int × Nat) => decide (a.2 ≥ b.2))
      (by
        intro a b c hab hbc
        simp at hab hbc ⊢
        exact Nat.le_trans hbc hab)
      (by
        intro a b
        simpa using Nat.le_total b.2 a.2)
      (countIds ids).toList)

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

private theorem sortedCounts_has_three (input : Day01Input) :
    ∃ first second third rest, sortedCounts input.val = first :: second :: third :: rest := by
  have hSubset : input.val.eraseDups ⊆ (sortedCounts input.val).map Prod.fst := by
    intro key hKey
    obtain ⟨n, hEntry⟩ := (ids_preserved input.val key).mp (List.mem_eraseDups.mp hKey)
    exact List.mem_map.mpr ⟨(key, n), (mem_sortedCounts input.val (key, n)).mpr hEntry, rfl⟩
  have hLength : 3 ≤ (sortedCounts input.val).length := by
    have hBound := (eraseDups_nodup input.val).length_le_of_subset hSubset
    simpa using Nat.le_trans input.property hBound
  generalize sortedCounts input.val = entries at hLength ⊢
  match entries with
  | first :: second :: third :: rest => exact ⟨first, second, third, rest, rfl⟩
  | [] | [_] | [_, _] => simp at hLength

private theorem sorted_entry_facts (ids : List Int) (key : Int) (n : Nat)
    (hSortedEntry : (key, n) ∈ sortedCounts ids) : key ∈ ids ∧ n = ids.count key := by
  have hMapEntry := (mem_sortedCounts ids (key, n)).mp hSortedEntry
  exact ⟨(ids_preserved ids key).mpr ⟨n, hMapEntry⟩, entry_count ids key n hMapEntry⟩

theorem solve_correct (input : Day01Input) : Spec.IsAnswer input (solve input) := by
  obtain ⟨⟨x, cx⟩, ⟨y, cy⟩, ⟨z, cz⟩, rest, hSorted⟩ := sortedCounts_has_three input
  obtain ⟨hx, hcx⟩ := sorted_entry_facts input.val x cx (by simp [hSorted])
  obtain ⟨hy, hcy⟩ := sorted_entry_facts input.val y cy (by simp [hSorted])
  obtain ⟨hz, hcz⟩ := sorted_entry_facts input.val z cz (by simp [hSorted])
  have hDistinct := sortedCounts_distinct input.val
  rw [hSorted] at hDistinct
  obtain ⟨hxOthers, hDistinctTail⟩ := List.pairwise_cons.mp hDistinct
  have hyOthers := (List.pairwise_cons.mp hDistinctTail).1
  have hxy : x ≠ y := hxOthers (y, cy) (by simp)
  have hxz : x ≠ z := hxOthers (z, cz) (by simp)
  have hyz : y ≠ z := hyOthers (z, cz) (by simp)
  have hOrdered := sortedCounts_ordered input.val
  rw [hSorted] at hOrdered
  obtain ⟨hxOrdered, hOrderedTail⟩ := List.pairwise_cons.mp hOrdered
  obtain ⟨hyOrdered, hOrderedFromZ⟩ := List.pairwise_cons.mp hOrderedTail
  have hzOrdered := (List.pairwise_cons.mp hOrderedFromZ).1
  have hxyCount : input.val.count x ≥ input.val.count y := by
    simpa [hcx, hcy] using hxOrdered (y, cy) (by simp)
  have hyzCount : input.val.count y ≥ input.val.count z := by
    simpa [hcy, hcz] using hyOrdered (z, cz) (by simp)
  have hOtherCounts : ∀ a ∈ input.val, a ∉ [x, y, z] → input.val.count a ≤ input.val.count z := by
    intro a ha haOther
    obtain ⟨ca, haEntry⟩ := (ids_preserved input.val a).mp ha
    have haSorted := (mem_sortedCounts input.val (a, ca)).mpr haEntry
    have haRest : (a, ca) ∈ rest := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at haOther
      simpa [hSorted, List.mem_cons, haOther.1, haOther.2.1, haOther.2.2] using haSorted
    have hca := entry_count input.val a ca haEntry
    simpa [hca, hcz] using hzOrdered (a, ca) haRest
  simp [solve, hSorted]
  exact ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, hxyCount, hyzCount, hOtherCounts, by simp⟩

end Correctness

def solution : Solution where
  Input := Day01Input
  Output := Int
  parse := parseInput
  part1 := { solve, spec := Spec.IsAnswer, correct := solve_correct }
  part2 := none
  formatOutput := toString

end AdventOfCode2026.Solutions.Day01
