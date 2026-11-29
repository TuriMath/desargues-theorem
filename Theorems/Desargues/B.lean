import Mathlib

/-!
# Desargues's theorem, statement B (Gauss)

Elementary phrasing in **homogeneous coordinates**. A point of the real projective plane is
written as a nonzero vector `p : Fin 3 → ℝ`; `p` and `t • p` (`t ≠ 0`) name the same point.
A line is likewise given by a nonzero normal vector `ℓ`, and the point `p` lies on it when
`p ⬝ᵥ ℓ = 0`. When `u` and `v` are two different points, `p` lies on the line through them
exactly when `det [p, u, v] = 0`.

Mapping from the source quote (Wikipedia lead, Freek 100 item 87) to the Lean below:

* "real projective plane" → points are nonzero vectors in `Fin 3 → ℝ`, up to scaling.
* "two triangles" abc, ABC → `a b c A B C : Fin 3 → ℝ`, with `det3 a b c ≠ 0` and
  `det3 A B C ≠ 0` (each triangle has three non-collinear vertices, all nonzero).
* corresponding vertices distinct (issue note) → `∀ t, A ≠ t • a` (and the same for b, c),
  so the lines aA, bB, cC exist.
* corresponding sides distinct (issue note) → `¬ SameLine a b A B` (and for ac, bc):
  A and B are not both on line ab.
* "corresponding sides … meet at points" → `P` on ab and on AB, `Q` on ac and on AC,
  `R` on bc and on BC (each `P Q R` nonzero).
* "on a line, called the axis of perspectivity" → a nonzero `ℓ` with
  `P ⬝ᵥ ℓ = Q ⬝ᵥ ℓ = R ⬝ᵥ ℓ = 0`. Together: `AxialPerspective`.
* "lines which run through corresponding vertices … meet at a point (the center)" →
  a nonzero `O` on line aA, on line bB and on line cC. That is `CentralPerspective`.
* "if and only if" → `AxialPerspective a b c A B C ↔ CentralPerspective a b c A B C`.
-/

namespace TuriMath.Desargues.B

/-- The 3×3 determinant with rows `u`, `v`, `w`. -/
noncomputable def det3 (u v w : Fin 3 → ℝ) : ℝ := Matrix.det (Matrix.of ![u, v, w])

/-- `p` lies on the line through the (distinct) points `u` and `v`. -/
def OnLine (p u v : Fin 3 → ℝ) : Prop := det3 p u v = 0

/-- The line through `u, v` and the line through `U, V` are the same line
(for `U ≠ V`: both `U` and `V` lie on line `uv`). -/
def SameLine (u v U V : Fin 3 → ℝ) : Prop := OnLine U u v ∧ OnLine V u v

/-- Central perspective: the lines aA, bB, cC all pass through one point `O`. -/
def CentralPerspective (a b c A B C : Fin 3 → ℝ) : Prop :=
  ∃ O : Fin 3 → ℝ, O ≠ 0 ∧ OnLine O a A ∧ OnLine O b B ∧ OnLine O c C

/-- Axial perspective: the meeting points P = ab ∩ AB, Q = ac ∩ AC, R = bc ∩ BC
all lie on one line, with normal vector `ℓ`. -/
def AxialPerspective (a b c A B C : Fin 3 → ℝ) : Prop :=
  ∃ P Q R ℓ : Fin 3 → ℝ, P ≠ 0 ∧ Q ≠ 0 ∧ R ≠ 0 ∧ ℓ ≠ 0 ∧
    OnLine P a b ∧ OnLine P A B ∧
    OnLine Q a c ∧ OnLine Q A C ∧
    OnLine R b c ∧ OnLine R B C ∧
    P ⬝ᵥ ℓ = 0 ∧ Q ⬝ᵥ ℓ = 0 ∧ R ⬝ᵥ ℓ = 0

/-- **Desargues's theorem** in the real projective plane, both directions. -/
def Statement : Prop :=
  ∀ a b c A B C : Fin 3 → ℝ,
    det3 a b c ≠ 0 → det3 A B C ≠ 0 →
    (∀ t : ℝ, A ≠ t • a) → (∀ t : ℝ, B ≠ t • b) → (∀ t : ℝ, C ≠ t • c) →
    ¬ SameLine a b A B → ¬ SameLine a c A C → ¬ SameLine b c B C →
    (AxialPerspective a b c A B C ↔ CentralPerspective a b c A B C)

/-! ## Sanity section and concrete checks -/

lemma det3_eq (u v w : Fin 3 → ℝ) :
    det3 u v w = u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 + u 1 * v 2 * w 0
      + u 2 * v 0 * w 1 - u 2 * v 1 * w 0 := by
  simp [det3, Matrix.det_fin_three]

/-- A vector with a nonzero coordinate is nonzero. -/
lemma ne_zero_of_coord {v : Fin 3 → ℝ} (i : Fin 3) (h : v i ≠ 0) : v ≠ 0 := by
  intro hv; exact h (by simp [hv])

/-! ### Example 1: affine points a=(0,0), b=(1,0), c=(0,1); center O=(1,1).
A = a + O, B = b + 2O, C = c + 3O, i.e. A=(1,1,2), B=(3,2,3), C=(3,4,4).
The side pairs meet at P=(-1,0,1), Q=(0,1,-2), R=(-3,2,-1), all on ℓ=(-1,-2,-1):
for P, (-1)(-1) + 0 + 1·(-1) = 0. -/

section Example1
local notation "a₁" => (![0, 0, 1] : Fin 3 → ℝ)
local notation "b₁" => (![1, 0, 1] : Fin 3 → ℝ)
local notation "c₁" => (![0, 1, 1] : Fin 3 → ℝ)
local notation "A₁" => (![1, 1, 2] : Fin 3 → ℝ)
local notation "B₁" => (![3, 2, 3] : Fin 3 → ℝ)
local notation "C₁" => (![3, 4, 4] : Fin 3 → ℝ)

/-- Sanity: all the hypotheses of `Statement` hold at once. -/
example :
    det3 a₁ b₁ c₁ ≠ 0 ∧ det3 A₁ B₁ C₁ ≠ 0 ∧
    (∀ t : ℝ, A₁ ≠ t • a₁) ∧ (∀ t : ℝ, B₁ ≠ t • b₁) ∧ (∀ t : ℝ, C₁ ≠ t • c₁) ∧
    ¬ SameLine a₁ b₁ A₁ B₁ ∧ ¬ SameLine a₁ c₁ A₁ C₁ ∧ ¬ SameLine b₁ c₁ B₁ C₁ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det3_eq]; norm_num
  · rw [det3_eq]; norm_num
  · intro t h; have := congrFun h 0; simp at this
  · intro t h; have h0 := congrFun h 0; have h1 := congrFun h 1; simp at h0 h1
  · intro t h; have h0 := congrFun h 0; simp at h0
  · rintro ⟨h, -⟩; simp only [OnLine, det3_eq] at h; norm_num at h
  · rintro ⟨h, -⟩; simp only [OnLine, det3_eq] at h; norm_num at h
  · rintro ⟨h, -⟩; simp only [OnLine, det3_eq] at h; norm_num at h

/-- Concrete check: the triangles are centrally perspective (center (1,1,1)). -/
example : CentralPerspective a₁ b₁ c₁ A₁ B₁ C₁ := by
  refine ⟨![1, 1, 1], ne_zero_of_coord 0 (by simp), ?_, ?_, ?_⟩ <;>
    simp only [OnLine, det3_eq] <;> norm_num

/-- Concrete check: and axially perspective (axis ℓ = (-1,-2,-1)). -/
example : AxialPerspective a₁ b₁ c₁ A₁ B₁ C₁ := by
  refine ⟨![-1, 0, 1], ![0, 1, -2], ![-3, 2, -1], ![-1, -2, -1],
    ne_zero_of_coord 0 (by simp), ne_zero_of_coord 1 (by simp),
    ne_zero_of_coord 0 (by simp), ne_zero_of_coord 0 (by simp), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [OnLine, det3_eq, dotProduct, Fin.sum_univ_three] <;> norm_num
end Example1

/-! ### Example 2: parallel sides. Affine a=(1,0), b=(0,1), c=(1,1) scaled by 2 from the
origin: A=(2,0), B=(0,2), C=(2,2). Every pair of corresponding sides is parallel, so they meet
at infinity: P=(-1,1,0), Q=(0,1,0), R=(1,0,0), all on the line at infinity ℓ=(0,0,1).
Center O=(0,0,1). No special case is needed in the projective plane. -/

section Example2
local notation "a₂" => (![1, 0, 1] : Fin 3 → ℝ)
local notation "b₂" => (![0, 1, 1] : Fin 3 → ℝ)
local notation "c₂" => (![1, 1, 1] : Fin 3 → ℝ)
local notation "A₂" => (![2, 0, 1] : Fin 3 → ℝ)
local notation "B₂" => (![0, 2, 1] : Fin 3 → ℝ)
local notation "C₂" => (![2, 2, 1] : Fin 3 → ℝ)

/-- Sanity: the hypotheses hold here too. -/
example :
    det3 a₂ b₂ c₂ ≠ 0 ∧ det3 A₂ B₂ C₂ ≠ 0 ∧
    (∀ t : ℝ, A₂ ≠ t • a₂) ∧ (∀ t : ℝ, B₂ ≠ t • b₂) ∧ (∀ t : ℝ, C₂ ≠ t • c₂) ∧
    ¬ SameLine a₂ b₂ A₂ B₂ ∧ ¬ SameLine a₂ c₂ A₂ C₂ ∧ ¬ SameLine b₂ c₂ B₂ C₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [det3_eq]; norm_num
  · rw [det3_eq]; norm_num
  · intro t h; have h0 := congrFun h 0; have h2 := congrFun h 2; simp at h0 h2; linarith
  · intro t h; have h1 := congrFun h 1; have h2 := congrFun h 2; simp at h1 h2; linarith
  · intro t h; have h0 := congrFun h 0; have h2 := congrFun h 2; simp at h0 h2; linarith
  · rintro ⟨h, -⟩; simp only [OnLine, det3_eq] at h; norm_num at h
  · rintro ⟨h, -⟩; simp only [OnLine, det3_eq] at h; norm_num at h
  · rintro ⟨h, -⟩; simp only [OnLine, det3_eq] at h; norm_num at h

example : CentralPerspective a₂ b₂ c₂ A₂ B₂ C₂ := by
  refine ⟨![0, 0, 1], ne_zero_of_coord 2 (by simp), ?_, ?_, ?_⟩ <;>
    simp only [OnLine, det3_eq] <;> norm_num

example : AxialPerspective a₂ b₂ c₂ A₂ B₂ C₂ := by
  refine ⟨![-1, 1, 0], ![0, 1, 0], ![1, 0, 0], ![0, 0, 1],
    ne_zero_of_coord 0 (by simp), ne_zero_of_coord 1 (by simp),
    ne_zero_of_coord 0 (by simp), ne_zero_of_coord 2 (by simp), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [OnLine, det3_eq, dotProduct, Fin.sum_univ_three]
end Example2

/-! ### Example 3: neither perspective. a=(0,0), b=(1,0), c=(0,1) and A=(2,1), B=(1,3),
C=(5,2) (affine, last coordinate 1). The lines aA, bB, cC have normals
a×A=(-1,2,0), b×B=(-3,0,3), c×C=(0,5,-5), and det of those is 45 ≠ 0, so they are
not concurrent. We check `¬ CentralPerspective`: any common point O must be 0. -/

example : ¬ CentralPerspective ![0, 0, 1] ![1, 0, 1] ![0, 1, 1] ![2, 1, 1] ![1, 3, 1]
    ![5, 2, 1] := by
  rintro ⟨O, hO, h1, h2, h3⟩
  simp only [OnLine, det3_eq] at h1 h2 h3
  simp at h1 h2 h3
  apply hO
  have e0 : O 0 = 0 := by linarith
  have e1 : O 1 = 0 := by linarith
  have e2 : O 2 = 0 := by linarith
  funext i; fin_cases i <;> simp [e0, e1, e2]

end TuriMath.Desargues.B
