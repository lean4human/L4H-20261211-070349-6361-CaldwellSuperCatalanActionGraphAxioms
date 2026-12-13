import ActionGraph.Tree
import D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence

namespace ActionGraph

open D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence

private abbrev SourceTree := D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.Tree

open private D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.grow_node
  D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.totalPaths
  D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.totalPaths_node
  D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.totalPaths_grow_zero
  D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.pathsFrom_sum
  D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.good_G
  from D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence

private noncomputable def encode (t : ScTree) : SourceTree :=
  ScTree.rec (motive_1 := fun _ => SourceTree) (motive_2 := fun _ => List SourceTree)
    (fun a _ cs => .node a cs) [] (fun _ _ c cs => c :: cs) t

private theorem encodeNode (a : ℕ) (cs : List ScTree) :
    encode (.node a cs) = .node a (cs.map encode) := by
  simp only [encode]
  congr 1
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons]; congr 1

private theorem pathsEncode (r k : ℕ) (t : ScTree) :
    D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.paths (encode t) r k = scPaths t r k := by
  induction r generalizing t with
  | zero => cases t with | node a cs => simp [encodeNode, D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.paths, scPaths]
  | succ r ih =>
    cases t with
    | node a cs =>
      simp only [encodeNode, D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.paths, scPaths, List.map_map, Function.comp_def, ih]

private theorem encodeGrow (n : ℕ) (t : ScTree) :
    encode (scGrow n t) = D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.grow n (encode t) := by
  induction t using treeInduction with
  | node a cs ih =>
    rw [growNode, encodeNode a cs, D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.grow_node, encodeNode]
    have hp (r : ℕ) := pathsEncode r n (.node a cs)
    rw [encodeNode] at hp
    simp only [List.map_append, List.map_replicate, encodeNode, List.map_nil,
      List.map_map, Function.comp_def, hp]
    congr 2
    exact List.map_congr_left (fun c hc => ih c hc)

private theorem encodeGraph (n : ℕ) : encode (scGraph n) = D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.G n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scGraph, encodeGrow, ih, D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.G]

private theorem countEncode (k : ℕ) (t : ScTree) :
    (scCountLabel t k : ℚ) = D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.totalPaths (encode t) 0 k := by
  induction t using treeInduction with
  | node a cs ih =>
    rw [countNode, encodeNode, D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.totalPaths_node, Nat.cast_add, Nat.cast_list_sum]
    simp only [D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.paths, List.map_map, Function.comp_def]
    congr 1
    exact congrArg List.sum (List.map_congr_left (fun c hc => ih c hc))

theorem countGraph (n : ℕ) :
    (scCountLabel (scGraph n) n : ℚ) = scSuperCatalan 0 n := by
  cases n with
  | zero => norm_num [scGraph, countNode, scSuperCatalan]
  | succ n =>
    rw [countEncode, encodeGraph, D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.G, D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.totalPaths_grow_zero (D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.good_G n)]
    change _ = S 0 (n + 1)
    rw [result n]
    apply Finset.sum_congr rfl
    intro r _
    rw [← D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.pathsFrom_sum (D5.S3.Combinatorics.Graph.SuperCatalanActionGraphRecurrence.good_G n)]
    rfl

end ActionGraph
