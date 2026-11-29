import Theorems.Desargues.A
import Theorems.Desargues.B

/-!
# Desargues: statements A and B are equivalent (Euler)

Bridge between Mathlib's `Projectivization` phrasing (A) and homogeneous coordinates (B).
Every translation is done at the level of vectors `mk v hv`; the two statements are matched
(hypotheses to hypotheses, conclusion to conclusion), never proved separately.
-/

namespace TuriMath.Desargues.Equiv

open Projectivization
open TuriMath.Desargues.B (det3 det3_eq)

abbrev Pt := A.Pt

/-- Independence of two vectors giving different points. -/
lemma indep_of_ne {u w : Fin 3 → ℝ} (hu : u ≠ 0) (hw : w ≠ 0)
    (h : Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ w hw) :
    ∀ s t : ℝ, s • u + t • w = 0 → s = 0 ∧ t = 0 := by
  intro s t hst
  by_cases hs : s = 0
  · subst hs
    simp only [zero_smul, zero_add, smul_eq_zero] at hst
    rcases hst with ht | ht
    · exact ⟨rfl, ht⟩
    · exact absurd ht hw
  · exfalso
    apply h
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨-t / s, ?_⟩
    have : s • u = -(t • w) := eq_neg_of_add_eq_zero_left hst
    have h2 : u = s⁻¹ • (-(t • w)) := by rw [← this, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rw [h2]; simp [smul_smul, div_eq_inv_mul, mul_comm]

/-- Points `mk v` on the line through `mk u`, `mk w` are those with `v` in the span. -/
lemma mem_line_iff (v u w : Fin 3 → ℝ) (hv : v ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0) :
    Projectivization.mk ℝ v hv ∈ A.line (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ w hw)
      ↔ v ∈ Submodule.span ℝ {u, w} := by
  constructor
  · intro h
    have hle : A.line (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ w hw) ≤
        (Submodule.span ℝ {u, w}).projectivization := by
      rw [Subspace.span_le_subspace_iff]
      rintro x (rfl | rfl) <;>
        exact (Submodule.mk_mem_projectivization_iff _ _).2 (Submodule.subset_span (by simp))
    exact (Submodule.mk_mem_projectivization_iff _ _).1 (hle h)
  · intro h
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 h
    rw [Subspace.mem_span]
    intro W hW
    rw [← Subspace.mem_submodule_iff _ hv]
    have h1 : u ∈ W.submodule := (Subspace.mem_submodule_iff _ hu).2 (hW (by simp))
    have h2 : w ∈ W.submodule := (Subspace.mem_submodule_iff _ hw).2 (hW (by simp))
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- With `u, w` independent: `det [v,u,w] = 0` iff `v` lies in their span. -/
lemma det_zero_iff_mem_span (v u w : Fin 3 → ℝ)
    (hind : ∀ s t : ℝ, s • u + t • w = 0 → s = 0 ∧ t = 0) :
    det3 v u w = 0 ↔ v ∈ Submodule.span ℝ {u, w} := by
  rw [Submodule.mem_span_pair]
  constructor
  · intro h
    have h' : (Matrix.of ![v, u, w]).det = 0 := h
    obtain ⟨c, hc, hcm⟩ := (Matrix.exists_vecMul_eq_zero_iff).2 h'
    have key : c 0 • v + c 1 • u + c 2 • w = 0 := by
      funext j
      have := congrFun hcm j
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at this
      simp; linarith
    by_cases h0 : c 0 = 0
    · exfalso
      rw [h0, zero_smul, zero_add] at key
      obtain ⟨h1, h2⟩ := hind _ _ key
      apply hc; funext i; fin_cases i <;> simp [h0, h1, h2]
    · refine ⟨-(c 1 / c 0), -(c 2 / c 0), ?_⟩
      have : c 0 • v = -(c 1 • u + c 2 • w) := eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])
      funext j
      have hj := congrFun this j
      simp at hj ⊢
      field_simp
      linarith
  · rintro ⟨s, t, rfl⟩
    simp only [det3_eq]; simp; ring

lemma mk_line_iff (v u w : Fin 3 → ℝ) (hv : v ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (h : Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ w hw) :
    Projectivization.mk ℝ v hv ∈ A.line (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ w hw)
      ↔ det3 v u w = 0 := by
  rw [mem_line_iff _ _ _ hv hu hw, det_zero_iff_mem_span _ _ _ (indep_of_ne hu hw h)]

lemma collinear_of_span (S : Set Pt) (x y : Fin 3 → ℝ)
    (h : ∀ v hv, Projectivization.mk ℝ v hv ∈ S → v ∈ Submodule.span ℝ {x, y}) :
    Projectivization.IsCollinear S := by
  have e : Subspace.submodule (Submodule.span ℝ {x, y}).projectivization =
      Submodule.span ℝ {x, y} := OrderIso.apply_symm_apply _ _
  refine ⟨(Submodule.span ℝ {x, y}).projectivization, ?_, ?_, ?_⟩
  · rw [e]; infer_instance
  · rw [e]
    have h2 := finrank_span_finset_le_card (R := ℝ) ({x, y} : Finset (Fin 3 → ℝ))
    have h3 : (({x, y} : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) = {x, y} := by simp
    rw [h3] at h2
    have h4 : ({x, y} : Finset (Fin 3 → ℝ)).card ≤ 2 := Finset.card_le_two
    exact h2.trans h4
  · intro s hs
    induction s using Projectivization.ind with | h v hv =>
    exact (Submodule.mk_mem_projectivization_iff _ _).2 (h v hv hs)

lemma collinear_iff_det (p q r : Fin 3 → ℝ) (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    Projectivization.IsCollinear ({Projectivization.mk ℝ p hp, Projectivization.mk ℝ q hq,
      Projectivization.mk ℝ r hr} : Set Pt) ↔ det3 p q r = 0 := by
  constructor
  · rintro ⟨M, hfin, hrank, hsub⟩
    by_contra hdet
    have hli : LinearIndependent ℝ ![p, q, r] := by
      have := (Matrix.linearIndependent_row_iff_isUnit (A := Matrix.of ![p, q, r])).2
        ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
      exact this
    have hspan : Submodule.span ℝ (Set.range ![p, q, r]) ≤
        M.submodule := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have : ∀ (v : Fin 3 → ℝ) (hv : v ≠ 0), Projectivization.mk ℝ v hv ∈ M → v ∈ M.submodule :=
        fun v hv h => (Subspace.mem_submodule_iff _ hv).2 h
      fin_cases i
      · exact this p hp (hsub (by simp))
      · exact this q hq (hsub (by simp))
      · exact this r hr (hsub (by simp))
    have h1 := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli] at h1
    simp at h1
    omega
  · intro h
    have h' : (Matrix.of ![p, q, r]).det = 0 := h
    obtain ⟨c, hc, hcm⟩ := (Matrix.exists_vecMul_eq_zero_iff).2 h'
    have key : c 0 • p + c 1 • q + c 2 • r = 0 := by
      funext j
      have := congrFun hcm j
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] at this
      simp; linarith
    have hc' : c 0 ≠ 0 ∨ c 1 ≠ 0 ∨ c 2 ≠ 0 := by
      by_contra hn
      push Not at hn
      apply hc; funext i; fin_cases i <;> simp [hn.1, hn.2.1, hn.2.2]
    have mem_or : ∀ (a b d : Fin 3 → ℝ) (α β γ : ℝ), α ≠ 0 → α • a + β • b + γ • d = 0 →
        a ∈ Submodule.span ℝ {b, d} := by
      intro a b d α β γ hα hk
      rw [Submodule.mem_span_pair]
      refine ⟨-(β / α), -(γ / α), ?_⟩
      have : α • a = -(β • b + γ • d) := eq_neg_of_add_eq_zero_left (by rwa [← add_assoc])
      funext j
      have hj := congrFun this j
      simp at hj ⊢
      field_simp
      linarith
    have sp : ∀ (a b d : Fin 3 → ℝ), a ∈ Submodule.span ℝ {b, d} →
        a ∈ Submodule.span ℝ {b, d} ∧ b ∈ Submodule.span ℝ {b, d} ∧
        d ∈ Submodule.span ℝ {b, d} := fun a b d h =>
      ⟨h, Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
    rcases hc' with h0 | h1 | h2
    · have hm := sp _ _ _ (mem_or p q r _ _ _ h0 key)
      refine collinear_of_span _ q r ?_
      intro v hv hvS
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff'] at hvS
      rcases hvS with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ <;> rw [← ht] <;>
        apply Submodule.smul_mem <;> tauto
    · have key' : c 1 • q + c 0 • p + c 2 • r = 0 := by rw [← key]; abel
      have hm := sp _ _ _ (mem_or q p r _ _ _ h1 key')
      refine collinear_of_span _ p r ?_
      intro v hv hvS
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff'] at hvS
      rcases hvS with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ <;> rw [← ht] <;>
        apply Submodule.smul_mem <;> tauto
    · have key' : c 2 • r + c 0 • p + c 1 • q = 0 := by rw [← key]; abel
      have hm := sp _ _ _ (mem_or r p q _ _ _ h2 key')
      refine collinear_of_span _ p q ?_
      intro v hv hvS
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Projectivization.mk_eq_mk_iff'] at hvS
      rcases hvS with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ <;> rw [← ht] <;>
        apply Submodule.smul_mem <;> tauto

lemma span_eq_of_mem (u w U V : Fin 3 → ℝ)
    (hu : ∀ s t : ℝ, s • u + t • w = 0 → s = 0 ∧ t = 0)
    (hU : ∀ s t : ℝ, s • U + t • V = 0 → s = 0 ∧ t = 0)
    (h1 : U ∈ Submodule.span ℝ {u, w}) (h2 : V ∈ Submodule.span ℝ {u, w}) :
    Submodule.span ℝ {U, V} = Submodule.span ℝ {u, w} := by
  have hle : Submodule.span ℝ {U, V} ≤ Submodule.span ℝ {u, w} := by
    rw [Submodule.span_le]
    rintro x (rfl | rfl) <;> assumption
  have li1 : LinearIndependent ℝ ![U, V] := LinearIndependent.pair_iff.2 hU
  have li2 : LinearIndependent ℝ ![u, w] := LinearIndependent.pair_iff.2 hu
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have e1 : Set.range ![U, V] = {U, V} := by
    ext x; simp [Matrix.range_cons, or_comm]
  have e2 : Set.range ![u, w] = {u, w} := by
    ext x; simp [Matrix.range_cons, or_comm]
  rw [← e1, ← e2, finrank_span_eq_card li1, finrank_span_eq_card li2]

lemma line_eq_iff (u w U V : Fin 3 → ℝ) (hu : u ≠ 0) (hw : w ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (h1 : Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ w hw)
    (h2 : Projectivization.mk ℝ U hU ≠ Projectivization.mk ℝ V hV) :
    A.line (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ w hw) =
      A.line (Projectivization.mk ℝ U hU) (Projectivization.mk ℝ V hV) ↔
    B.SameLine u w U V := by
  constructor
  · intro h
    have hUm : Projectivization.mk ℝ U hU ∈ A.line (Projectivization.mk ℝ u hu)
        (Projectivization.mk ℝ w hw) := by
      rw [h]; exact Subspace.subset_span _ (by simp)
    have hVm : Projectivization.mk ℝ V hV ∈ A.line (Projectivization.mk ℝ u hu)
        (Projectivization.mk ℝ w hw) := by
      rw [h]; exact Subspace.subset_span _ (by simp)
    exact ⟨(mk_line_iff _ _ _ hU hu hw h1).1 hUm, (mk_line_iff _ _ _ hV hu hw h1).1 hVm⟩
  · rintro ⟨hU', hV'⟩
    have iu := indep_of_ne hu hw h1
    have iU := indep_of_ne hU hV h2
    have m1 := (det_zero_iff_mem_span _ _ _ iu).1 hU'
    have m2 := (det_zero_iff_mem_span _ _ _ iu).1 hV'
    have e := span_eq_of_mem u w U V iu iU m1 m2
    refine SetLike.ext fun x => ?_
    induction x using Projectivization.ind with | h v hv =>
    show _ ∈ (A.line _ _ : Set Pt) ↔ _ ∈ (A.line _ _ : Set Pt)
    simp only [SetLike.mem_coe]
    rw [mem_line_iff _ _ _ hv hu hw, mem_line_iff _ _ _ hv hU hV, e]

section Translate

variable {a b c X Y Z : Fin 3 → ℝ} {ha : a ≠ 0} {hb : b ≠ 0} {hc : c ≠ 0}
  {hX : X ≠ 0} {hY : Y ≠ 0} {hZ : Z ≠ 0}

lemma central_iff
    (h1 : Projectivization.mk ℝ a ha ≠ Projectivization.mk ℝ X hX)
    (h2 : Projectivization.mk ℝ b hb ≠ Projectivization.mk ℝ Y hY)
    (h3 : Projectivization.mk ℝ c hc ≠ Projectivization.mk ℝ Z hZ) :
    A.CentralPerspective (Projectivization.mk ℝ a ha) (Projectivization.mk ℝ b hb)
      (Projectivization.mk ℝ c hc) (Projectivization.mk ℝ X hX) (Projectivization.mk ℝ Y hY)
      (Projectivization.mk ℝ Z hZ) ↔ B.CentralPerspective a b c X Y Z := by
  constructor
  · rintro ⟨o, h1', h2', h3'⟩
    induction o using Projectivization.ind with | h O hO =>
    exact ⟨O, hO, (mk_line_iff _ _ _ hO ha hX h1).1 h1', (mk_line_iff _ _ _ hO hb hY h2).1 h2',
      (mk_line_iff _ _ _ hO hc hZ h3).1 h3'⟩
  · rintro ⟨O, hO, h1', h2', h3'⟩
    exact ⟨Projectivization.mk ℝ O hO, (mk_line_iff _ _ _ hO ha hX h1).2 h1',
      (mk_line_iff _ _ _ hO hb hY h2).2 h2', (mk_line_iff _ _ _ hO hc hZ h3).2 h3'⟩

/-- A nonzero `ℓ` orthogonal to `P, Q, R` exists iff `det [P,Q,R] = 0`. -/
lemma exists_normal_iff (P Q R : Fin 3 → ℝ) :
    (∃ ℓ : Fin 3 → ℝ, ℓ ≠ 0 ∧ P ⬝ᵥ ℓ = 0 ∧ Q ⬝ᵥ ℓ = 0 ∧ R ⬝ᵥ ℓ = 0) ↔ det3 P Q R = 0 := by
  have : det3 P Q R = 0 ↔ (Matrix.of ![P, Q, R]).det = 0 := Iff.rfl
  rw [this, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨ℓ, hℓ, h1, h2, h3⟩
    refine ⟨ℓ, hℓ, ?_⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, h1, h2, h3]
  · rintro ⟨ℓ, hℓ, h⟩
    refine ⟨ℓ, hℓ, ?_, ?_, ?_⟩
    · simpa [Matrix.mulVec] using congrFun h 0
    · simpa [Matrix.mulVec] using congrFun h 1
    · simpa [Matrix.mulVec] using congrFun h 2

lemma axial_iff
    (h1 : Projectivization.mk ℝ a ha ≠ Projectivization.mk ℝ b hb)
    (h2 : Projectivization.mk ℝ X hX ≠ Projectivization.mk ℝ Y hY)
    (h3 : Projectivization.mk ℝ a ha ≠ Projectivization.mk ℝ c hc)
    (h4 : Projectivization.mk ℝ X hX ≠ Projectivization.mk ℝ Z hZ)
    (h5 : Projectivization.mk ℝ b hb ≠ Projectivization.mk ℝ c hc)
    (h6 : Projectivization.mk ℝ Y hY ≠ Projectivization.mk ℝ Z hZ) :
    A.AxialPerspective (Projectivization.mk ℝ a ha) (Projectivization.mk ℝ b hb)
      (Projectivization.mk ℝ c hc) (Projectivization.mk ℝ X hX) (Projectivization.mk ℝ Y hY)
      (Projectivization.mk ℝ Z hZ) ↔ B.AxialPerspective a b c X Y Z := by
  constructor
  · rintro ⟨p, q, r, ⟨hp1, hp2⟩, ⟨hq1, hq2⟩, ⟨hr1, hr2⟩, hcol⟩
    induction p using Projectivization.ind with | h P hP =>
    induction q using Projectivization.ind with | h Q hQ =>
    induction r using Projectivization.ind with | h R hR =>
    rw [collinear_iff_det _ _ _ hP hQ hR, ← exists_normal_iff] at hcol
    obtain ⟨ℓ, hℓ, l1, l2, l3⟩ := hcol
    exact ⟨P, Q, R, ℓ, hP, hQ, hR, hℓ, (mk_line_iff _ _ _ hP ha hb h1).1 hp1,
      (mk_line_iff _ _ _ hP hX hY h2).1 hp2, (mk_line_iff _ _ _ hQ ha hc h3).1 hq1,
      (mk_line_iff _ _ _ hQ hX hZ h4).1 hq2, (mk_line_iff _ _ _ hR hb hc h5).1 hr1,
      (mk_line_iff _ _ _ hR hY hZ h6).1 hr2, l1, l2, l3⟩
  · rintro ⟨P, Q, R, ℓ, hP, hQ, hR, hℓ, p1, p2, q1, q2, r1, r2, l1, l2, l3⟩
    refine ⟨_, _, _, ⟨(mk_line_iff _ _ _ hP ha hb h1).2 p1, (mk_line_iff _ _ _ hP hX hY h2).2 p2⟩,
      ⟨(mk_line_iff _ _ _ hQ ha hc h3).2 q1, (mk_line_iff _ _ _ hQ hX hZ h4).2 q2⟩,
      ⟨(mk_line_iff _ _ _ hR hb hc h5).2 r1, (mk_line_iff _ _ _ hR hY hZ h6).2 r2⟩, ?_⟩
    rw [collinear_iff_det _ _ _ hP hQ hR, ← exists_normal_iff]
    exact ⟨ℓ, hℓ, l1, l2, l3⟩

end Translate

lemma mk_eq_iff {u w : Fin 3 → ℝ} {hu : u ≠ 0} {hw : w ≠ 0} :
    Projectivization.mk ℝ u hu = Projectivization.mk ℝ w hw ↔ ∃ t : ℝ, w = t • u := by
  rw [eq_comm, Projectivization.mk_eq_mk_iff']
  exact exists_congr fun t => eq_comm

lemma ne_zero_of_det {a b c : Fin 3 → ℝ} (h : det3 a b c ≠ 0) : a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> apply h <;> simp [det3_eq]

lemma tri_ne {a b c : Fin 3 → ℝ} (h : det3 a b c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Projectivization.mk ℝ a ha ≠ Projectivization.mk ℝ b hb ∧
    Projectivization.mk ℝ a ha ≠ Projectivization.mk ℝ c hc ∧
    Projectivization.mk ℝ b hb ≠ Projectivization.mk ℝ c hc := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hm <;> obtain ⟨t, rfl⟩ := mk_eq_iff.1 hm <;> apply h <;>
    simp only [det3_eq, Pi.smul_apply, smul_eq_mul] <;> ring

theorem equiv_aux : A.Statement ↔ B.Statement := by
  constructor
  · intro hA a b c X Y Z d1 d2 n1 n2 n3 s1 s2 s3
    obtain ⟨ha, hb, hc⟩ := ne_zero_of_det d1
    obtain ⟨hX, hY, hZ⟩ := ne_zero_of_det d2
    obtain ⟨m1, m2, m3⟩ := tri_ne d1 ha hb hc
    obtain ⟨M1, M2, M3⟩ := tri_ne d2 hX hY hZ
    have ne : ∀ (u w : Fin 3 → ℝ) (hu : u ≠ 0) (hw : w ≠ 0), (∀ t : ℝ, w ≠ t • u) →
        Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ w hw := by
      intro u w hu hw h hm
      obtain ⟨t, ht⟩ := mk_eq_iff.1 hm
      exact h t ht
    have e1 := ne a X ha hX n1
    have e2 := ne b Y hb hY n2
    have e3 := ne c Z hc hZ n3
    rw [← axial_iff m1 M1 m2 M2 m3 M3, ← central_iff e1 e2 e3]
    refine hA _ _ _ _ _ _ ?_ ?_ e1 e2 e3 ?_ ?_ ?_
    · rw [collinear_iff_det _ _ _ ha hb hc]; exact d1
    · rw [collinear_iff_det _ _ _ hX hY hZ]; exact d2
    · rw [Ne, line_eq_iff _ _ _ _ ha hb hX hY m1 M1]; exact s1
    · rw [Ne, line_eq_iff _ _ _ _ ha hc hX hZ m2 M2]; exact s2
    · rw [Ne, line_eq_iff _ _ _ _ hb hc hY hZ m3 M3]; exact s3
  · intro hB a b c x y z c1 c2 n1 n2 n3 l1 l2 l3
    induction a using Projectivization.ind with | h a ha =>
    induction b using Projectivization.ind with | h b hb =>
    induction c using Projectivization.ind with | h c hc =>
    induction x using Projectivization.ind with | h X hX =>
    induction y using Projectivization.ind with | h Y hY =>
    induction z using Projectivization.ind with | h Z hZ =>
    rw [collinear_iff_det _ _ _ ha hb hc] at c1
    rw [collinear_iff_det _ _ _ hX hY hZ] at c2
    obtain ⟨m1, m2, m3⟩ := tri_ne c1 ha hb hc
    obtain ⟨M1, M2, M3⟩ := tri_ne c2 hX hY hZ
    rw [axial_iff m1 M1 m2 M2 m3 M3, central_iff n1 n2 n3]
    have ne : ∀ (u w : Fin 3 → ℝ) (hu : u ≠ 0) (hw : w ≠ 0),
        Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ w hw → ∀ t : ℝ, w ≠ t • u :=
      fun u w hu hw h t ht => h (mk_eq_iff.2 ⟨t, ht⟩)
    refine hB a b c X Y Z c1 c2 (ne _ _ ha hX n1) (ne _ _ hb hY n2) (ne _ _ hc hZ n3) ?_ ?_ ?_
    · rwa [← line_eq_iff _ _ _ _ ha hb hX hY m1 M1]
    · rwa [← line_eq_iff _ _ _ _ ha hc hX hZ m2 M2]
    · rwa [← line_eq_iff _ _ _ _ hb hc hY hZ m3 M3]

end TuriMath.Desargues.Equiv

/-- Statements A and B of Desargues's theorem are equivalent. -/
theorem TuriMath.Desargues.equiv :
    TuriMath.Desargues.A.Statement ↔ TuriMath.Desargues.B.Statement :=
  TuriMath.Desargues.Equiv.equiv_aux
