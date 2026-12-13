import Target

namespace ActionGraph

theorem treeInduction {P : ScTree → Prop}
    (node : ∀ a cs, (∀ c ∈ cs, P c) → P (.node a cs)) (t : ScTree) : P t :=
  ScTree.rec (motive_1 := P) (motive_2 := fun cs => ∀ c ∈ cs, P c) node
    (by simp) (fun c cs hc hcs d hd => by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact hcs d hd) t

theorem growNode (n a : ℕ) (cs : List ScTree) :
    scGrow n (.node a cs) = .node a (cs.map (scGrow n) ++
      List.replicate
        (∑ r ∈ Finset.range (n + 1), scPaths (.node a cs) r n * 2 / 2 ^ r)
        (.node (n + 1) [])) := by
  simp only [scGrow]
  congr 2
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons]; congr 1

theorem countNode (a k : ℕ) (cs : List ScTree) :
    scCountLabel (.node a cs) k =
      (if a = k then 1 else 0) + (cs.map (fun t => scCountLabel t k)).sum := by
  simp only [scCountLabel]
  congr 2
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons]; congr 1

end ActionGraph
