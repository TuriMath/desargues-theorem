import Theorems.Desargues.A
import Theorems.Desargues.B
import Theorems.Desargues.Equiv

/-!
# Desargues: the proof (Euler)

We prove statement B in homogeneous coordinates and transport it to A along `equiv`.

For vectors `a b X Y` put `pt a b X Y = [abY] • X - [abX] • Y` (`[uvw] = det3 u v w`); it is the
intersection point `(a×b)×(X×Y)` of the lines `ab` and `XY`. With `P = pt a b X Y`,
`Q = pt a c X Z`, `R = pt b c Y Z`:

* `det [P,Q,R] = M · [XYZ]` with `M = [abY][acX][bcZ] - [abX][acZ][bcY]`;
* `[abc] · det [a×X, b×Y, c×Z] = -M`;
* axial perspectivity ⟺ `det [P,Q,R] = 0`, central ⟺ `det [a×X, b×Y, c×Z] = 0`.
-/

namespace TuriMath.Desargues.Proof

open TuriMath.Desargues.B (det3 det3_eq OnLine SameLine)

/-- Cross product. -/
def cr (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Intersection point of lines `ab` and `XY`. -/
noncomputable def pt (a b X Y : Fin 3 → ℝ) : Fin 3 → ℝ := det3 a b Y • X - det3 a b X • Y

lemma det3_dot (O u v : Fin 3 → ℝ) : det3 O u v = O ⬝ᵥ cr u v := by
  simp only [det3_eq, cr, dotProduct, Fin.sum_univ_three]
  simp; ring

lemma cyc (u v w : Fin 3 → ℝ) : det3 u v w = det3 v w u := by
  simp only [det3_eq]; ring

lemma det3_smul (l m n : ℝ) (P Q R : Fin 3 → ℝ) :
    det3 (l • P) (m • Q) (n • R) = l * m * n * det3 P Q R := by
  simp only [det3_eq, Pi.smul_apply, smul_eq_mul]; ring

lemma det_comb (s1 t1 s2 t2 s3 t3 : ℝ) (X Y Z : Fin 3 → ℝ) :
    det3 (s1 • X - t1 • Y) (s2 • X - t2 • Z) (s3 • Y - t3 • Z) =
      (s1 * t2 * s3 - t1 * s2 * t3) * det3 X Y Z := by
  simp only [det3_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma det3_sub_smul (s t : ℝ) (X Y u v : Fin 3 → ℝ) :
    det3 (s • X - t • Y) u v = s * det3 X u v - t * det3 Y u v := by
  simp only [det3_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma pt_on_ab (a b X Y : Fin 3 → ℝ) : det3 (pt a b X Y) a b = 0 := by
  unfold pt
  rw [det3_sub_smul, cyc X a b, cyc Y a b]
  simp only [det3_eq]; ring

lemma pt_on_XY (a b X Y : Fin 3 → ℝ) : det3 (pt a b X Y) X Y = 0 := by
  unfold pt
  rw [det3_sub_smul]
  have h1 : det3 X X Y = 0 := by simp only [det3_eq]; ring
  have h2 : det3 Y X Y = 0 := by simp only [det3_eq]; ring
  rw [h1, h2]; ring

lemma pt_ne (a b X Y W : Fin 3 → ℝ) (hd : det3 X Y W ≠ 0)
    (hs : ¬ (det3 X a b = 0 ∧ det3 Y a b = 0)) : pt a b X Y ≠ 0 := by
  intro h
  apply hs
  have e1 : det3 (pt a b X Y) Y W = det3 a b Y * det3 X Y W := by
    unfold pt; rw [det3_sub_smul]
    have : det3 Y Y W = 0 := by simp only [det3_eq]; ring
    rw [this]; ring
  have e2 : det3 (pt a b X Y) X W = det3 a b X * det3 X Y W := by
    unfold pt; rw [det3_sub_smul]
    have h0 : det3 X X W = 0 := by simp only [det3_eq]; ring
    have h3 : det3 Y X W = - det3 X Y W := by simp only [det3_eq]; ring
    rw [h0, h3]; ring
  rw [h] at e1 e2
  have z : ∀ (u : Fin 3 → ℝ) (v w : Fin 3 → ℝ), det3 (0 : Fin 3 → ℝ) v w = 0 := by
    intro u v w; simp [det3_eq]
  rw [z a] at e1 e2
  have h1 : det3 a b Y = 0 := by
    rcases mul_eq_zero.1 e1.symm with h | h
    · exact h
    · exact absurd h hd
  have h2 : det3 a b X = 0 := by
    rcases mul_eq_zero.1 e2.symm with h | h
    · exact h
    · exact absurd h hd
  rw [cyc X a b, cyc Y a b]
  exact ⟨h2, h1⟩

lemma pt_eq_cr (a b X Y : Fin 3 → ℝ) : pt a b X Y = cr (cr a b) (cr X Y) := by
  funext i
  fin_cases i <;>
    simp only [pt, cr, det3_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;>
    simp <;> ring

lemma cross_zero (u n1 n2 : Fin 3 → ℝ) (h1 : u ⬝ᵥ n1 = 0) (h2 : u ⬝ᵥ n2 = 0) :
    ∀ i k, u i * cr n1 n2 k = u k * cr n1 n2 i := by
  simp only [dotProduct, Fin.sum_univ_three] at h1 h2
  intro i k
  fin_cases i <;> fin_cases k <;> simp [cr] <;>
    first
    | linear_combination (n1 0) * h2 - (n2 0) * h1
    | linear_combination (-(n1 0)) * h2 + (n2 0) * h1
    | linear_combination (n1 1) * h2 - (n2 1) * h1
    | linear_combination (-(n1 1)) * h2 + (n2 1) * h1
    | linear_combination (n1 2) * h2 - (n2 2) * h1
    | linear_combination (-(n1 2)) * h2 + (n2 2) * h1

lemma par_of_cross (u w : Fin 3 → ℝ) (hw : w ≠ 0) (h : ∀ i k, u i * w k = u k * w i) :
    ∃ l : ℝ, u = l • w := by
  obtain ⟨k, hk⟩ : ∃ k, w k ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hw (funext hn)
  refine ⟨u k / w k, ?_⟩
  funext i
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linarith [h i k]

/-- Any point on both lines `ab` and `XY` is a multiple of `pt a b X Y`. -/
lemma unique_pt (a b X Y P : Fin 3 → ℝ) (hne : pt a b X Y ≠ 0)
    (h1 : det3 P a b = 0) (h2 : det3 P X Y = 0) : ∃ l : ℝ, P = l • pt a b X Y := by
  rw [det3_dot] at h1 h2
  refine par_of_cross _ _ hne ?_
  rw [pt_eq_cr]
  exact cross_zero P _ _ h1 h2

lemma key_axial (a b c X Y Z : Fin 3 → ℝ) :
    det3 (pt a b X Y) (pt a c X Z) (pt b c Y Z) =
      (det3 a b Y * det3 a c X * det3 b c Z - det3 a b X * det3 a c Z * det3 b c Y) *
        det3 X Y Z := by
  unfold pt
  exact det_comb _ _ _ _ _ _ _ _ _

lemma key_central (a b c X Y Z : Fin 3 → ℝ) :
    det3 a b c * det3 (cr a X) (cr b Y) (cr c Z) =
      -(det3 a b Y * det3 a c X * det3 b c Z - det3 a b X * det3 a c Z * det3 b c Y) := by
  simp only [det3_eq, cr]
  simp
  ring

theorem statement_B : B.Statement := by
  intro a b c X Y Z d1 d2 _ _ _ s1 s2 s3
  have hP : pt a b X Y ≠ 0 := pt_ne a b X Y Z d2 (fun h => s1 ⟨h.1, h.2⟩)
  have hQ : pt a c X Z ≠ 0 := by
    refine pt_ne a c X Z Y ?_ (fun h => s2 ⟨h.1, h.2⟩)
    intro h; apply d2; simp only [det3_eq] at h ⊢; linarith
  have hR : pt b c Y Z ≠ 0 := by
    refine pt_ne b c Y Z X ?_ (fun h => s3 ⟨h.1, h.2⟩)
    intro h; apply d2; simp only [det3_eq] at h ⊢; linarith
  set M := det3 a b Y * det3 a c X * det3 b c Z - det3 a b X * det3 a c Z * det3 b c Y with hM
  have kc := key_central a b c X Y Z
  have ka := key_axial a b c X Y Z
  rw [← hM] at kc ka
  have hax : B.AxialPerspective a b c X Y Z ↔ M = 0 := by
    constructor
    · rintro ⟨P, Q, R, l, hP0, hQ0, hR0, hl, p1, p2, q1, q2, r1, r2, l1, l2, l3⟩
      obtain ⟨u, hu⟩ := unique_pt a b X Y P hP p1 p2
      obtain ⟨v, hv⟩ := unique_pt a c X Z Q hQ q1 q2
      obtain ⟨w, hw⟩ := unique_pt b c Y Z R hR r1 r2
      have hdet : det3 P Q R = 0 :=
        (Equiv.exists_normal_iff P Q R).1 ⟨l, hl, l1, l2, l3⟩
      have hu0 : u ≠ 0 := by rintro rfl; apply hP0; rw [hu]; simp
      have hv0 : v ≠ 0 := by rintro rfl; apply hQ0; rw [hv]; simp
      have hw0 : w ≠ 0 := by rintro rfl; apply hR0; rw [hw]; simp
      rw [hu, hv, hw, det3_smul, ka] at hdet
      have : M * det3 X Y Z = 0 := by
        rcases mul_eq_zero.1 hdet with h | h
        · exact absurd h (mul_ne_zero (mul_ne_zero hu0 hv0) hw0)
        · exact h
      exact (mul_eq_zero.1 this).resolve_right d2
    · intro hM0
      have hdet : det3 (pt a b X Y) (pt a c X Z) (pt b c Y Z) = 0 := by rw [ka, hM0]; ring
      obtain ⟨l, hl, l1, l2, l3⟩ := (Equiv.exists_normal_iff _ _ _).2 hdet
      exact ⟨_, _, _, l, hP, hQ, hR, hl, pt_on_ab _ _ _ _, pt_on_XY _ _ _ _,
        pt_on_ab _ _ _ _, pt_on_XY _ _ _ _, pt_on_ab _ _ _ _, pt_on_XY _ _ _ _, l1, l2, l3⟩
  have hce : B.CentralPerspective a b c X Y Z ↔ det3 (cr a X) (cr b Y) (cr c Z) = 0 := by
    rw [← Equiv.exists_normal_iff]
    constructor
    · rintro ⟨O, hO, h1, h2, h3⟩
      refine ⟨O, hO, ?_, ?_, ?_⟩
      · rw [dotProduct_comm, ← det3_dot]; exact h1
      · rw [dotProduct_comm, ← det3_dot]; exact h2
      · rw [dotProduct_comm, ← det3_dot]; exact h3
    · rintro ⟨O, hO, h1, h2, h3⟩
      refine ⟨O, hO, ?_, ?_, ?_⟩
      · rw [OnLine, det3_dot, ← dotProduct_comm]; exact h1
      · rw [OnLine, det3_dot, ← dotProduct_comm]; exact h2
      · rw [OnLine, det3_dot, ← dotProduct_comm]; exact h3
  rw [hax, hce]
  constructor
  · intro h; rw [h] at kc; simpa [d1] using kc
  · intro h; rw [h] at kc; simpa using kc.symm

end TuriMath.Desargues.Proof

/-- **Desargues's theorem** (statement A). -/
theorem TuriMath.Desargues.main : TuriMath.Desargues.A.Statement :=
  TuriMath.Desargues.equiv.2 TuriMath.Desargues.Proof.statement_B
