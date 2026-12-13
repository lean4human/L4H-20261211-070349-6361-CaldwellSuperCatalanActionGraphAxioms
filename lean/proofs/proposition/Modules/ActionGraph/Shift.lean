import ActionGraph.Tree

namespace ActionGraph

inductive Height : ℕ → ScTree → Prop where
  | node (n a : ℕ) (cs : List ScTree) :
      (n = 0 → cs = []) →
      (∀ c ∈ cs, Height (n - 1) c) → Height n (.node a cs)

private theorem leafHeight (n a : ℕ) : Height n (.node a []) :=
  .node n a [] (fun _ => rfl) (by simp)

private theorem growHeight (stage bound : ℕ) (t : ScTree) (ht : Height bound t) :
    Height (bound + 1) (scGrow stage t) := by
  induction t using treeInduction generalizing bound with
  | node a cs ih =>
    cases ht with
    | node _ _ _ emptyAtZero children =>
      rw [growNode]
      constructor
      · omega
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨child, hchild, rfl⟩ := List.mem_map.mp hc
        have hb : 0 < bound := by
          by_contra! h
          simp [emptyAtZero (by omega)] at hchild
        convert ih child hchild (bound - 1) (children child hchild) using 1
        omega
      · have hleaf := (List.eq_of_mem_replicate hc)
        subst c
        exact leafHeight _ _

private theorem graphHeight (n : ℕ) : Height n (scGraph n) := by
  induction n with
  | zero => exact leafHeight 0 0
  | succ n ih => exact growHeight n n (scGraph n) ih

private theorem pathsAboveHeight (t : ScTree) (bound r k : ℕ) (ht : Height bound t)
    (hr : bound < r) : scPaths t r k = 0 := by
  induction t using treeInduction generalizing bound r with
  | node a cs ih =>
    cases ht with
    | node _ _ _ emptyAtZero children =>
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hzero : cs.map (fun c => scPaths c r k) = cs.map (fun _ => 0) := by
        apply List.map_congr_left
        intro c hc
        have hb : 0 < bound := by
          by_contra! h
          simp [emptyAtZero (by omega)] at hc
        exact ih c hc (bound - 1) r (children c hc) (by omega)
      simp [scPaths, hzero]

private noncomputable def shiftTree (shift : ℕ) (t : ScTree) : ScTree :=
  ScTree.rec (motive_1 := fun _ => ScTree) (motive_2 := fun _ => List ScTree)
    (fun a _ cs => .node (a + shift) cs) [] (fun _ _ c cs => c :: cs) t

private theorem shiftNode (s a : ℕ) (cs : List ScTree) :
    shiftTree s (.node a cs) = .node (a + s) (cs.map (shiftTree s)) := by
  simp only [shiftTree]
  congr 1
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons]; congr 1

private theorem pathsShift (s r k : ℕ) (t : ScTree) :
    scPaths (shiftTree s t) r (k + s) = scPaths t r k := by
  induction r generalizing t with
  | zero => cases t with | node a cs => simp [shiftNode, scPaths]
  | succ r ih =>
    cases t with
    | node a cs => simp only [shiftNode, scPaths, List.map_map, Function.comp_def, ih]

private theorem growShift (s stage b : ℕ) (t : ScTree) (ht : Height b t) (hb : b ≤ stage) :
    scGrow (stage + s) (shiftTree s t) = shiftTree s (scGrow stage t) := by
  induction t using treeInduction generalizing b with
  | node a cs ih =>
    have hadd :
        (∑ r ∈ Finset.range (stage + s + 1),
          scPaths (.node a cs) r stage * 2 / 2 ^ r) =
        ∑ r ∈ Finset.range (stage + 1), scPaths (.node a cs) r stage * 2 / 2 ^ r := by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro r _ hr
        have hp : b < r := by
          simp only [Finset.mem_range, not_lt] at hr
          omega
        simp [pathsAboveHeight _ _ _ _ ht hp]
    rw [shiftNode, growNode, growNode, shiftNode]
    have hp (r : ℕ) := pathsShift s r stage (.node a cs)
    rw [shiftNode] at hp
    simp only [List.map_append, List.map_replicate, shiftNode, List.map_nil, List.map_map,
      Function.comp_def, hp, hadd]
    rw [show stage + s + 1 = stage + 1 + s by omega]
    congr 2
    apply List.map_congr_left
    intro c hc
    cases ht with
    | node _ _ _ _ children =>
      exact ih c hc (b - 1) (children c hc) (by omega)

private theorem shiftIso (s : ℕ) (t : ScTree) : ScShiftedIso s (shiftTree s t) t := by
  induction t using treeInduction with
  | node a cs ih =>
    rw [shiftNode]
    refine .node rfl (finCongr (List.length_map _)) ?_
    intro i
    simpa only [List.get_eq_getElem, List.getElem_map, finCongr_apply, Fin.val_cast] using
      ih (cs.get ((finCongr (List.length_map (f := shiftTree s))) i))
        (List.get_mem _ _)

private theorem subtreeNode {u : ScTree} {a : ℕ} {cs : List ScTree}
    (hu : ScSubtree u (.node a cs)) : u = .node a cs ∨ ∃ c ∈ cs, ScSubtree u c := by
  cases hu with
  | root => exact Or.inl rfl
  | child i hu => exact Or.inr ⟨cs.get i, List.get_mem _ _, hu⟩

private theorem subtreeGrow (stage : ℕ) (u t : ScTree) (hu : ScSubtree u (scGrow stage t)) :
    u = .node (stage + 1) [] ∨ ∃ v, ScSubtree v t ∧ u = scGrow stage v := by
  induction t using treeInduction with
  | node a cs ih =>
    rw [growNode] at hu
    rcases subtreeNode hu with he | ⟨c, hc, huc⟩
    · exact Or.inr ⟨.node a cs, .root, he.trans (growNode _ _ _).symm⟩
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨child, hchild, rfl⟩ := List.mem_map.mp hc
        rcases ih child hchild huc with hleaf | ⟨v, hv, he⟩
        · exact Or.inl hleaf
        · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hchild
          exact Or.inr ⟨v, .child i hv, he⟩
      · have he := List.eq_of_mem_replicate hc
        subst c
        rcases subtreeNode huc with hu | ⟨_, hmem, _⟩
        · exact Or.inl hu
        · simp at hmem

private theorem subtreeIsShift (n : ℕ) (u : ScTree) (hu : ScSubtree u (scGraph n)) :
    ∃ k s, k + s = n ∧ u = shiftTree s (scGraph k) := by
  induction n generalizing u with
  | zero =>
    change ScSubtree u (.node 0 []) at hu
    rcases subtreeNode hu with hu | ⟨_, hmem, _⟩
    · exact ⟨0, 0, rfl, hu⟩
    · simp at hmem
  | succ n ih =>
    change ScSubtree u (scGrow n (scGraph n)) at hu
    rcases subtreeGrow n u (scGraph n) hu with hleaf | ⟨v, hv, he⟩
    · exact ⟨0, n + 1, by omega, by simpa [scGraph, shiftNode] using hleaf⟩
    · obtain ⟨k, s, hstage, rfl⟩ := ih v hv
      refine ⟨k + 1, s, by omega, ?_⟩
      rw [he, ← hstage, growShift s k k (scGraph k) (graphHeight k) le_rfl]
      rfl

theorem subtreeGraph (n : ℕ) (u : ScTree) (hu : ScSubtree u (scGraph n)) :
    ∃ k s : ℕ, k ≤ n ∧ ScShiftedIso s u (scGraph k) := by
  obtain ⟨k, s, hsum, rfl⟩ := subtreeIsShift n u hu
  exact ⟨k, s, by omega, shiftIso s (scGraph k)⟩

end ActionGraph
