import Std.Tactic

/-! Arithmetic of the reported case estimates in both versions of ECCC TR26-260.
    A positive integer gate weight permits all rational weights after rescaling.
    These lemmas concern the estimates and do not postulate a gate rewrite. -/
namespace McspLean.PotentialBounds

/-- I has weight u, a pair has weight p, and a gate has weight w.
The two inequalities are the published creation and release estimates. -/
theorem revised_cap (w u p c : Int)
    (hcreate : c ≤ 2*w + 2*u - p) (hrelease : u ≤ 2*w + p) :
    c - u ≤ 4*w := by omega

/-- In the first version, h is the discount on an unpaired degree-one
parameter. The rows come from Cases 3, 8 (two parents of degree two and
k=1, k₁=0), and 10, respectively. -/
theorem first_version_cap (w u p h c : Int)
    (hrelease : u ≤ 2*w + p) (hchild : c ≤ 3*w + u + h)
    (hpair : c ≤ 2*w + 2*u - h - p) : 2*(c-u) ≤ 7*w := by omega

/-- The listed gate weights attain all binding estimates in the two caps. -/
theorem optimal_binding_rows :
    (10 : Int) = 2*1 + 2*6 - 4 ∧ (6 : Int) = 2*1 + 4 ∧
    (7 : Int) = 2*2 + 3 ∧ (14 : Int) = 3*2 + 7 + 1 ∧
    (14 : Int) = 2*2 + 2*7 - 1 - 3 := by decide

structure Stage where
  active : Int
  potential : Int

def stepSlack (x y : Stage) : Int :=
  x.potential - y.potential - 10*(x.active - y.active)

def lastStage (x : Stage) : List Stage → Stage
  | [] => x
  | y :: ys => lastStage y ys

def totalSlack (x : Stage) : List Stage → Int
  | [] => 0
  | y :: ys => stepSlack x y + totalSlack y ys

theorem slack_telescopes (x : Stage) (xs : List Stage) :
    totalSlack x xs =
      x.potential - (lastStage x xs).potential - 10*(x.active - (lastStage x xs).active) := by
  induction xs generalizing x with
  | nil => simp [totalSlack, lastStage]
  | cons y ys ih =>
    simp only [totalSlack, lastStage, stepSlack, ih y]
    omega

/-- Exact accounting along any trace starting at potential gates + 6*used.
On a correct complete disperser trace the terms beyond the leading bound
are nonnegative under the paper's step and stopping hypotheses. -/
theorem surplus_identity (n d gates used : Int) (xs : List Stage) :
    let start : Stage := ⟨n, gates + 6*used⟩
    let finish := lastStage start xs
    gates = 4*n - 10*d + 6*(n-used) + 10*(d-finish.active)
      + finish.potential + totalSlack start xs := by
  dsimp only
  rw [slack_telescopes]
  dsimp only
  omega

end McspLean.PotentialBounds
