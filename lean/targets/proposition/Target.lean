import Mathlib

-- Child list positions represent distinct vertices, including equal subtrees.
inductive ScTree where
  | node (label : ℕ) (children : List ScTree)

def scPaths : ScTree → ℕ → ℕ → ℕ
  | .node label _, 0, target => if label = target then 1 else 0
  | .node _ children, r + 1, target =>
      (children.map (fun child => scPaths child r target)).sum
termination_by structural _ r _ => r

noncomputable def scGrow (n : ℕ) (tree : ScTree) : ScTree :=
  ScTree.rec (motive_1 := fun _ => ScTree) (motive_2 := fun _ => List ScTree)
    (fun label children grown => .node label (grown ++
      List.replicate
        (Finset.sum (Finset.range (n + 1))
          (fun r => scPaths (.node label children) r n * 2 / 2 ^ r))
        (.node (n + 1) [])))
    [] (fun _ _ child grown => child :: grown) tree

noncomputable def scGraph : ℕ → ScTree
  | 0 => .node 0 []
  | n + 1 => scGrow n (scGraph n)

noncomputable def scCountLabel (tree : ScTree) (target : ℕ) : ℕ :=
  ScTree.rec (motive_1 := fun _ => ℕ) (motive_2 := fun _ => List ℕ)
    (fun label _ counts => (if label = target then 1 else 0) + counts.sum)
    [] (fun _ _ count counts => count :: counts) tree

def scSuperCatalan (m n : ℕ) : ℚ :=
  ((2 * m).factorial * (2 * n).factorial : ℚ) /
    (m.factorial * n.factorial * (m + n).factorial)

-- Selecting a child position and repeating this step reaches a rooted subtree.
inductive ScSubtree (subtree : ScTree) : ScTree → Prop where
  | root : ScSubtree subtree subtree
  | child {label : ℕ} {children : List ScTree} (i : Fin children.length) :
      ScSubtree subtree (children.get i) → ScSubtree subtree (.node label children)

-- The bijection of child positions permits arbitrary sibling order.
inductive ScShiftedIso (shift : ℕ) : ScTree → ScTree → Prop where
  | node {a b : ℕ} {cs ds : List ScTree} (label_eq : a = b + shift)
      (matching : Fin cs.length ≃ Fin ds.length)
      (children_iso : ∀ i : Fin cs.length, ScShiftedIso shift (cs.get i) (ds.get (matching i))) :
      ScShiftedIso shift (.node a cs) (.node b ds)

-- The growth rule appends only vertices of the new stage label.
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (scCountLabel (scGraph n) n : ℚ) = scSuperCatalan 0 n ∧
    (∀ subtree : ScTree, ScSubtree subtree (scGraph n) →
      ∃ k shift : ℕ, k ≤ n ∧ ScShiftedIso shift subtree (scGraph k))
