import Mathlib

/-!
# Desargues's theorem: statement A (Noether)

Setting: the real projective plane `ℙ ℝ (Fin 3 → ℝ)`, the projectivization of a 3-dimensional real
vector space (Mathlib's `Projectivization`). Lines are Mathlib's projective subspaces; the line
through two distinct points `x, y` is `Projectivization.Subspace.span {x, y}`. Collinearity is
Mathlib's `Projectivization.IsCollinear`.
-/

namespace TuriMath.Desargues.A

open Projectivization

/-- The real projective plane: lines through the origin of `ℝ³`. -/
abbrev Pt : Type := Projectivization ℝ (Fin 3 → ℝ)

/-- The line through two points (the projective span of `{x, y}`). -/
noncomputable abbrev line (x y : Pt) : Projectivization.Subspace ℝ (Fin 3 → ℝ) :=
  Projectivization.Subspace.span {x, y}

/-- The triangles `abc` and `ABC` are in perspective centrally: the lines `aA`, `bB`, `cC`
through corresponding vertices meet at one point (the center of perspectivity). -/
def CentralPerspective (a b c A B C : Pt) : Prop :=
  ∃ o : Pt, o ∈ line a A ∧ o ∈ line b B ∧ o ∈ line c C

/-- The triangles `abc` and `ABC` are in perspective axially: corresponding sides meet at points
`p ∈ ab ∩ AB`, `q ∈ ac ∩ AC`, `r ∈ bc ∩ BC` that lie on one line (the axis of perspectivity).
Since corresponding sides are assumed distinct, each such intersection point is unique, so
"there exist such points, collinear" is the same as "the intersection points are collinear". -/
def AxialPerspective (a b c A B C : Pt) : Prop :=
  ∃ p q r : Pt,
    (p ∈ line a b ∧ p ∈ line A B) ∧
    (q ∈ line a c ∧ q ∈ line A C) ∧
    (r ∈ line b c ∧ r ∈ line B C) ∧
    IsCollinear ({p, q, r} : Set Pt)

/-- **Desargues's theorem** (Freek 100, item 87), in the real projective plane.

Source → Lean, one line each:
* "In projective geometry … true for the real projective plane" → points are `Pt = ℙ ℝ (Fin 3 → ℝ)`,
  lines are `Projectivization.Subspace.span {x, y}`.
* "Two triangles" → `a b c` and `A B C`, each nondegenerate: `¬ IsCollinear {a, b, c}`,
  `¬ IsCollinear {A, B, C}` (issue notes).
* corresponding vertices distinct, so lines `Aa, Bb, Cc` are defined → `a ≠ A`, `b ≠ B`, `c ≠ C`.
* corresponding sides distinct, so each pair meets in one point → `line a b ≠ line A B`,
  `line a c ≠ line A C`, `line b c ≠ line B C`.
* "in perspective axially if and only if … in perspective centrally" → `AxialPerspective … ↔
  CentralPerspective …` (both directions).
* "corresponding sides … meet at points on a line" → `AxialPerspective`: points of `ab ∩ AB`,
  `ac ∩ AC`, `bc ∩ BC` that are collinear.
* "lines which run through corresponding vertices … meet at a point" → `CentralPerspective`:
  one point on `aA`, `bB` and `cC`. -/
def Statement : Prop :=
  ∀ a b c A B C : Pt,
    ¬ IsCollinear ({a, b, c} : Set Pt) →
    ¬ IsCollinear ({A, B, C} : Set Pt) →
    a ≠ A → b ≠ B → c ≠ C →
    line a b ≠ line A B → line a c ≠ line A C → line b c ≠ line B C →
    (AxialPerspective a b c A B C ↔ CentralPerspective a b c A B C)

/-! ## Sanity section: the hypotheses of `Statement` can all hold at once.

Witness: `a, b, c` the coordinate points `[1:0:0], [0:1:0], [0:0:1]`, and `A, B, C = b, c, a`
(the same triangle, vertices rotated). -/

section Sanity

/-- Coordinate point `[e_i]`. -/
noncomputable abbrev e (i : Fin 3) : Pt :=
  Projectivization.mk ℝ (Pi.single i (1 : ℝ)) (by simp)

/-- The coordinate triangle is not collinear. -/
theorem e_not_collinear : ¬ IsCollinear ({e 0, e 1, e 2} : Set Pt) := by
  rintro ⟨M, hfin, hrank, hsub⟩
  have hmem : ∀ i : Fin 3, (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ∈ M.submodule := by
    intro i
    rw [Subspace.mem_submodule_iff _ (by simp)]
    apply hsub
    fin_cases i <;> simp
  have htop : M.submodule = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro v
    rw [pi_eq_sum_univ v]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    convert hmem i using 1
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [htop, finrank_top, Module.finrank_fin_fun] at hrank
  omega

/-- `[e_k]` is not on the line `[e_i][e_j]` for distinct `i, j, k`. -/
theorem e_not_mem_line (i j k : Fin 3) (hi : i ≠ k) (hj : j ≠ k) : e k ∉ line (e i) (e j) := by
  intro h
  have hle : line (e i) (e j) ≤
      (Submodule.span ℝ {Pi.single i (1 : ℝ), Pi.single j (1 : ℝ)}).projectivization := by
    rw [Subspace.span_le_subspace_iff]
    rintro x (rfl | rfl) <;>
      exact (Submodule.mk_mem_projectivization_iff _ _).2 (Submodule.subset_span (by simp))
  have hk := hle h
  rw [Submodule.mk_mem_projectivization_iff, Submodule.mem_span_pair] at hk
  obtain ⟨s, t, hst⟩ := hk
  have := congrFun hst k
  simp [Ne.symm hi, Ne.symm hj] at this

theorem line_ne (i j k : Fin 3) (hi : i ≠ k) (hj : j ≠ k) :
    line (e i) (e j) ≠ line (e j) (e k) := by
  intro h
  apply e_not_mem_line i j k hi hj
  rw [h]
  exact Subspace.subset_span _ (by simp)

theorem e_ne (i j : Fin 3) (h : i ≠ j) : e i ≠ e j := by
  intro hij
  rw [Projectivization.mk_eq_mk_iff] at hij
  obtain ⟨u, hu⟩ := hij
  have := congrFun hu j
  simp only [Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne' h] at this
  rw [Units.smul_def, smul_eq_mul, mul_one] at this
  exact u.ne_zero this

/-- All hypotheses of `Statement` hold together for `abc = e0 e1 e2`, `ABC = e1 e2 e0`. -/
example :
    ¬ IsCollinear ({e 0, e 1, e 2} : Set Pt) ∧
    ¬ IsCollinear ({e 1, e 2, e 0} : Set Pt) ∧
    e 0 ≠ e 1 ∧ e 1 ≠ e 2 ∧ e 2 ≠ e 0 ∧
    line (e 0) (e 1) ≠ line (e 1) (e 2) ∧
    line (e 0) (e 2) ≠ line (e 1) (e 0) ∧
    line (e 1) (e 2) ≠ line (e 2) (e 0) := by
  refine ⟨e_not_collinear, ?_, e_ne 0 1 (by decide), e_ne 1 2 (by decide), e_ne 2 0 (by decide),
    line_ne 0 1 2 (by decide) (by decide), ?_,
    line_ne 1 2 0 (by decide) (by decide)⟩
  · have : ({e 1, e 2, e 0} : Set Pt) = {e 0, e 1, e 2} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [this]; exact e_not_collinear
  · have h1 : line (e 0) (e 2) = line (e 2) (e 0) := by
      unfold line; rw [Set.pair_comm]
    have h2 : line (e 1) (e 0) = line (e 0) (e 1) := by
      unfold line; rw [Set.pair_comm]
    rw [h1, h2]
    exact line_ne 2 0 1 (by decide) (by decide)

end Sanity

end TuriMath.Desargues.A
