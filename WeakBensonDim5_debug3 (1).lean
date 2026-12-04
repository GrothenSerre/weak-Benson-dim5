import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Trace
import Mathlib.GroupTheory.PGroup
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Artinian.Module

-- Diagnostic only: force sequential elaboration for meaningful checkpoints.
set_option Elab.async false

#eval "CHECKPOINT: imports completed"

set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-!
# Weak Benson in dimension five

Verified partial formalization, Lean and mathlib v4.36.0.

The file proves `weakBenson5_of_rankTwo`, `even_of_fourSplit`,
`two_projectors_even`, and the scalar descent theorem `descent_dim5`.
In the descent theorem the assertion over the algebraic closure is a hypothesis.
The remaining reductions in the original draft are `central_reduction`,
`subgroup_selection`, and `pair_reduction`. The general dimension-five
assertion is still open in this formalization.
-/
namespace WeakBensonDim5

noncomputable section

open Matrix
open scoped BigOperators

universe u v

abbrev Mat (k : Type u) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev EndMat (k : Type u) [Field k] (n : ℕ) := Mat k n →ₗ[k] Mat k n
abbrev Rep (k : Type u) [Field k] (G : Type v) [Group G] (n : ℕ) :=
  G →* (Mat k n)ˣ

/-- Explicit bridge between matrix rank and the dimension of the image.
    On older mathlib versions this is definitional; newer ones use a lemma. -/
theorem matrix_rank_bridge {k : Type u} [Field k] {n : ℕ} (M : Mat k n) :
    Module.finrank k (Matrix.toLinAlgEquiv' M).range = M.rank := by
  first
  | rfl
  | exact Matrix.finrank_range_mulVecLin M
  | change Module.finrank k M.mulVecLin.range = M.rank
    exact Matrix.finrank_range_mulVecLin M

section Definitions

variable {k : Type u} [Field k] {G : Type v} [Group G] {n : ℕ}

def IsTwoGroup (G : Type v) [Fintype G] : Prop :=
  ∃ e : ℕ, Fintype.card G = 2 ^ e

def Indecomp (ρ : Rep k G n) : Prop :=
  ∀ E : Mat k n, E * E = E →
    (∀ g : G, E * (ρ g : Mat k n) = (ρ g : Mat k n) * E) →
    E = 0 ∨ E = 1

def conj (ρ : Rep k G n) (g : G) (X : Mat k n) : Mat k n :=
  (ρ g : Mat k n) * X * (↑((ρ g)⁻¹) : Mat k n)

def Equivariant (ρ : Rep k G n) (F : EndMat k n) : Prop :=
  ∀ g X, F (conj ρ g X) = conj ρ g (F X)

def sl (k : Type u) [Field k] (n : ℕ) : Submodule k (Mat k n) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) k k)

/-- The extension by zero of a projector on the traceless summand. -/
structure TraceProjector (F : EndMat k n) : Prop where
  idem : ∀ X, F (F X) = F X
  kills_one : F 1 = 0
  trace_zero : ∀ X, Matrix.trace (F X) = 0

noncomputable def linRank (F : EndMat k n) : ℕ :=
  Module.finrank k (LinearMap.range F)

/-- For odd n in characteristic two this is the Weak Benson assertion:
    every direct summand of sl(V) has even dimension. -/
def WeakBenson (ρ : Rep k G n) : Prop :=
  ∀ F : EndMat k n, TraceProjector F → Equivariant ρ F →
    linRank F % 2 = 0

end Definitions

section MatrixCore

variable {k : Type u} [Field k] [CharP k 2]

/-- The anticommutator, equal to the commutator in characteristic two. -/
def ad {n : ℕ} (D : Mat k n) : EndMat k n :=
  LinearMap.mulLeft k D + LinearMap.mulRight k D

omit [CharP k 2] in
@[simp] theorem ad_apply {n : ℕ} (D X : Mat k n) :
    ad D X = D * X + X * D := rfl

omit [CharP k 2] in
theorem ad_add_apply {n : ℕ} (A B X : Mat k n) :
    ad (A + B) X = ad A X + ad B X := by
  simp only [ad_apply, add_mul, mul_add]
  abel

theorem ad_sq (D X : Mat k 3) :
    ad D (ad D X) = ad (D * D) X := by
  simp only [ad_apply]
  calc
    _ = (D * D) * X + X * (D * D) +
          (D * X * D + D * X * D) := by noncomm_ring
    _ = _ := by
      have hz : D * X * D + D * X * D = (0 : Mat k 3) := by
        ext i j
        simp [CharTwo.add_self_eq_zero]
      rw [hz, add_zero]

/-- The two projectors in the normalized basis on page 3. -/
def pg : Mat k 3 := !![0, 0, 0; 0, 1, 0; 0, 0, 0]

def ph (a b : k) : Mat k 3 :=
  !![0, a, a*b; 0, 1, b; 0, 0, 0]

def r (c : k) : Mat k 3 := !![0, 0, c; 0, 0, 0; 0, 0, 0]

theorem pg_ph_square (a b : k) :
    (pg + ph a b) * (pg + ph a b) = r (a*b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pg, ph, r, Matrix.mul_apply, Fin.sum_univ_succ,
      CharTwo.add_self_eq_zero]

omit [CharP k 2] in
theorem r_square (c : k) : r c * r c = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [r, Matrix.mul_apply, Fin.sum_univ_succ]

omit [CharP k 2] in
/-- Explicit formula for ad(c E13). Indices in Lean start at zero. -/
theorem ad_r_formula (c : k) (X : Mat k 3) :
    ad (r c) X =
      !![c * X 2 0, c * X 2 1, c * X 2 2 + X 0 0 * c;
         0, 0, X 1 0 * c;
         0, 0, X 2 0 * c] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [r, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

theorem ad_r_square (c : k) (X : Mat k 3) :
    ad (r c) (ad (r c) X) = 0 := by
  rw [ad_sq, r_square]
  simp

/-- Exactness on sl_3, by constructing a traceless preimage explicitly.
    This supplies the final homology calculation on page 3 directly. -/
theorem ad_r_preimage (c : k) (hc : c ≠ 0) (X : Mat k 3)
    (ht : X.trace = 0) (hd : ad (r c) X = 0) :
    ∃ Y : Mat k 3, Y.trace = 0 ∧ ad (r c) Y = X := by
  rw [ad_r_formula] at hd
  have h20' := congrArg (fun A : Mat k 3 => A 0 0) hd
  have h21' := congrArg (fun A : Mat k 3 => A 0 1) hd
  have h10' := congrArg (fun A : Mat k 3 => A 1 2) hd
  have hdiag' := congrArg (fun A : Mat k 3 => A 0 2) hd
  have h20 : X 2 0 = 0 := by
    have he : c * X 2 0 = 0 := by simpa using h20'
    exact (mul_eq_zero.mp he).resolve_left hc
  have h21 : X 2 1 = 0 := by
    have he : c * X 2 1 = 0 := by simpa using h21'
    exact (mul_eq_zero.mp he).resolve_left hc
  have h10 : X 1 0 = 0 := by
    have he : X 1 0 * c = 0 := by simpa using h10'
    exact (mul_eq_zero.mp he).resolve_right hc
  have hdiag : c * X 2 2 + X 0 0 * c = 0 := by
    simpa using hdiag'
  have hsum : c * (X 2 2 + X 0 0) = 0 := by
    rw [mul_add, mul_comm c (X 0 0)]
    exact hdiag
  have h22 : X 2 2 = X 0 0 :=
    CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left hc)
  have h11 : X 1 1 = 0 := by
    rw [Matrix.trace_fin_three, h22] at ht
    calc
      X 1 1 = X 0 0 + X 1 1 + X 0 0 := by
        rw [add_comm (X 0 0) (X 1 1), add_assoc,
          CharTwo.add_self_eq_zero, add_zero]
      _ = 0 := ht
  have hdiv (x : k) : c * (x / c) = x := by
    rw [mul_comm, div_mul_cancel₀ x hc]
  let Y : Mat k 3 :=
    !![0, 0, 0; X 1 2 / c, X 0 2 / c, 0;
       X 0 0 / c, X 0 1 / c, X 0 2 / c]
  refine ⟨Y, ?_, ?_⟩
  · simp [Y, Matrix.trace_fin_three, CharTwo.add_self_eq_zero]
  · rw [ad_r_formula]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, h20, h21, h10, h22, h11, hc,
        hdiv]

end MatrixCore

section Parity

variable {k : Type u} [Field k]
variable {M : Type v} [AddCommGroup M] [Module k M] [FiniteDimensional k M]

/-- A commuting projector on a square-zero complex has even rank if
    every closed element of its image is exact in the ambient complex. -/
theorem even_rank_of_exact
    (F d : M →ₗ[k] M)
    (hidem : ∀ x, F (F x) = F x)
    (hcomm : ∀ x, F (d x) = d (F x))
    (hsq : ∀ x, d (d x) = 0)
    (hpre : ∀ x : M, x ∈ LinearMap.range F → d x = 0 →
      ∃ y : M, d y = x) :
    Module.finrank k (LinearMap.range F) % 2 = 0 := by
  let W := LinearMap.range F
  have hfix (x : W) : F (x : M) = (x : M) := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy, hidem]
  have hstable (x : W) : d (x : M) ∈ W := by
    refine ⟨d (x : M), ?_⟩
    rw [hcomm, hfix]
  let D : W →ₗ[k] W :=
    { toFun := fun x => ⟨d (x : M), hstable x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact d.map_add (x : M) (y : M)
      map_smul' := by
        intro c x
        apply Subtype.ext
        exact d.map_smul c (x : M) }
  have hExact : LinearMap.range D = LinearMap.ker D := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      apply LinearMap.mem_ker.mpr
      apply Subtype.ext
      change d (d (y : M)) = 0
      exact hsq y
    · intro hx
      have hx0 : d (x : M) = 0 := by
        have he := LinearMap.mem_ker.mp hx
        exact congrArg (fun z : W => (z : M)) he
      obtain ⟨y, hy⟩ := hpre x x.property hx0
      refine ⟨⟨F y, ⟨y, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change d (F y) = (x : M)
      rw [← hcomm y, hy, hfix]
  have hdim := LinearMap.finrank_range_add_finrank_ker D
  rw [← hExact] at hdim
  change Module.finrank k W % 2 = 0
  omega

end Parity

section LastCase

variable {k : Type u} [Field k] [CharP k 2]

/-- Page 3: the two induced block projections force even rank. -/
theorem two_projectors_even (a b : k) (ha : a ≠ 0) (hb : b ≠ 0)
    (F : EndMat k 3) (hF : TraceProjector F)
    (hg : ∀ X, F (ad pg X) = ad pg (F X))
    (hh : ∀ X, F (ad (ph a b) X) = ad (ph a b) (F X)) :
    linRank F % 2 = 0 := by
  have hD (X : Mat k 3) :
      F (ad (pg + ph a b) X) = ad (pg + ph a b) (F X) := by
    rw [ad_add_apply, map_add, hg, hh, ← ad_add_apply]
  have hR (X : Mat k 3) :
      F (ad (r (a*b)) X) = ad (r (a*b)) (F X) := by
    calc
      _ = F (ad (pg + ph a b) (ad (pg + ph a b) X)) := by
        rw [ad_sq, pg_ph_square]
      _ = ad (pg + ph a b) (F (ad (pg + ph a b) X)) := hD _
      _ = ad (pg + ph a b) (ad (pg + ph a b) (F X)) := by rw [hD]
      _ = _ := by rw [ad_sq, pg_ph_square]
  unfold linRank
  apply even_rank_of_exact F (ad (r (a*b))) hF.idem hR (ad_r_square (a*b))
  intro X hx hd
  obtain ⟨Y, hY⟩ := hx
  have ht : X.trace = 0 := by rw [← hY]; exact hF.trace_zero Y
  obtain ⟨Z, _, hZ⟩ := ad_r_preimage (a*b) (mul_ne_zero ha hb) X ht hd
  exact ⟨Z, hZ⟩

end LastCase

/-! ## Group-theoretic reductions (pages 1–3) -/
section GroupReductions

variable {k : Type u} [Field k] [CharP k 2]
variable {G : Type v} [Group G] [Fintype G]

/-- The coordinates x, U (dimension three), y used on page 2. -/
def block5 (a b : Fin 3 → k) (c : k) : Mat k 5 :=
  !![1, a 0, a 1, a 2, c;
     0, 1,   0,   0,   b 0;
     0, 0,   1,   0,   b 1;
     0, 0,   0,   1,   b 2;
     0, 0,   0,   0,   1]

def NoRankTwo (ρ : Rep k G 5) : Prop :=
  ∀ g : G, (ρ g)^2 = 1 → ((ρ g : Mat k 5) - 1).rank ≠ 2

/-- Coordinates after a rank-one central involution, when the action on U
    is trivial. The element z acts as I + E15. -/
structure BlockData (ρ : Rep k G 5) where
  z : G
  a : G → Fin 3 → k
  b : G → Fin 3 → k
  c : G → k
  form : ∀ g, (ρ g : Mat k 5) = block5 (a g) (b g) (c g)
  z_form : (ρ z : Mat k 5) = block5 0 0 1

/-- A rank-four indecomposable direct summand after restricting to H.
    Indecomposability on im E is expressed using sub-idempotents of E. -/
def FourSplit (ρ : Rep k G 5) : Prop :=
  ∃ (H : Subgroup G) (E : Mat k 5),
    E * E = E ∧ E.rank = 4 ∧
    (∀ h : H, E * (ρ (h : G) : Mat k 5) = (ρ (h : G) : Mat k 5) * E) ∧
    (∀ Q : Mat k 5, Q * Q = Q → E * Q = Q → Q * E = Q →
      (∀ h : H, Q * (ρ (h : G) : Mat k 5) = (ρ (h : G) : Mat k 5) * Q) →
      Q = 0 ∨ Q = E)

def pair (a b : Fin 3 → k) : k := ∑ i, a i * b i

/-- The exceptional case (3) on page 2, with g,h of order four in the image. -/
structure PairCase {ρ : Rep k G 5} (B : BlockData ρ) where
  g : G
  h : G
  g_nonzero : pair (B.a g) (B.b g) ≠ 0
  h_nonzero : pair (B.a h) (B.b h) ≠ 0
  a_independent : ∀ c : k, B.a h ≠ c • B.a g
  b_independent : ∀ c : k, B.b h ≠ c • B.b g
  pairing_rank_one :
    pair (B.a g) (B.b g) * pair (B.a h) (B.b h) =
      pair (B.a g) (B.b h) * pair (B.a h) (B.b g)

end GroupReductions
end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section

open LinearMap Module

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Fitting decomposition applied to an endomorphism in the commutant. -/
theorem commuting_nilpotent_of_nonzero_kernel
    (T : I → Module.End k V)
    (hi : ∀ p : Module.End k V, IsIdempotentElem p →
      (∀ i, Commute p (T i)) → p = 0 ∨ p = 1)
    (D : Module.End k V) (hc : ∀ i, Commute D (T i))
    {x : V} (hx : x ≠ 0) (hDx : D x = 0) : IsNilpotent D := by
  obtain ⟨n, hn, hnpos⟩ := (D.eventually_isCompl_ker_pow_range_pow.and
    (Filter.eventually_ge_atTop 1)).exists
  let A := D ^ n
  let P := A.ker.projection A.range hn
  have Pid : IsIdempotentElem P := Submodule.isIdempotentElem_projection hn
  have hPK : P.range = A.ker := Submodule.range_projection hn
  have hPR : P.ker = A.range := Submodule.ker_projection hn
  have commP (i : I) : Commute P (T i) := by
    rw [Pid.commute_iff, hPK, hPR]
    have eq (v : V) : A (T i v) = T i (A v) := DFunLike.congr_fun ((hc i).pow_left n).eq v
    constructor
    · intro v hv
      change A (T i v) = 0
      rw [eq, show A v = 0 from hv, map_zero]
    · rintro v ⟨w, rfl⟩
      exact ⟨T i w, eq _⟩
  have hxK : x ∈ A.ker := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    change (D ^ (j+1)) x = 0
    rw [pow_succ]
    change (D ^ j) (D x) = 0
    rw [hDx, map_zero]
  rcases hi P Pid commP with h | h
  · have hh := Submodule.projection_apply_of_mem_left hn hxK
    change P x = x at hh
    exact (hx (by simpa [h] using hh.symm)).elim
  · refine ⟨n, ?_⟩
    change A = 0
    apply LinearMap.range_eq_bot.mp
    rw [← hPR, h]
    exact LinearMap.ker_id

/-- An intertwiner of an even-dimensional indecomposable has zero trace. -/
theorem trace_commuting_even [IsAlgClosed k] [CharP k 2] [Nontrivial V]
    (T : I → Module.End k V)
    (hi : ∀ p : Module.End k V, IsIdempotentElem p →
      (∀ i, Commute p (T i)) → p = 0 ∨ p = 1)
    (hdim : 2 ∣ Module.finrank k V)
    (f : Module.End k V) (hc : ∀ i, Commute f (T i)) : LinearMap.trace k V f = 0 := by
  obtain ⟨c, hc'⟩ := f.exists_eigenvalue
  obtain ⟨x, hx⟩ := hc'.exists_hasEigenvector
  let D : Module.End k V := f - c • 1
  have hD (i : I) : Commute D (T i) :=
    (hc i).sub_left ((Commute.one_left _).smul_left c)
  have hnil := commuting_nilpotent_of_nonzero_kernel T hi D hD hx.2
    (show D x = 0 by simp [D, hx.apply_eq_smul])
  have ht := (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  have hz : (Module.finrank k V : k) = 0 := (CharP.cast_eq_zero_iff k 2 _).2 hdim
  simpa [D, map_sub, LinearMap.trace_one, hz] using ht

end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section
open LinearMap Module

variable {k V I : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Every functional given by tracing against an intertwiner annihilates an
even-dimensional indecomposable direct summand. -/
theorem corner_trace_zero [IsAlgClosed k] [CharP k 2]
    (T : I → Module.End k V) (E : Module.End k V) (hE : IsIdempotentElem E)
    (hET : ∀ i, Commute E (T i))
    (hcorner : ∀ p : Module.End k V, IsIdempotentElem p →
      E * p = p → p * E = p → (∀ i, Commute p (T i)) → p = 0 ∨ p = E)
    (hdim : Module.finrank k E.range = 4)
    (S : Module.End k V) (hS : ∀ i, Commute S (T i)) :
    LinearMap.trace k V (E * S) = 0 := by
  let W := E.range
  let ι : W →ₗ[k] V := E.range.subtype
  let π : V →ₗ[k] W := E.rangeRestrict
  have retr (w : W) : π (ι w) = w := by
    apply Subtype.ext
    exact (LinearMap.IsIdempotentElem.mem_range_iff hE).mp w.property
  have coeπ (v : V) : ι (π v) = E v := rfl
  let t (i : I) := π ∘ₗ T i ∘ₗ ι
  have ti (i : I) (w : W) : ι (t i w) = T i (ι w) := by
    change E (T i (ι w)) = T i (ι w)
    have h := DFunLike.congr_fun (hET i).eq (ι w)
    change E (T i (ι w)) = T i (E (ι w)) at h
    rw [h, show E (ι w) = ι w from (LinearMap.IsIdempotentElem.mem_range_iff hE).mp w.property]
  have pt (i : I) (v : V) : π (T i v) = t i (π v) := by
    apply Subtype.ext
    change ι (π (T i v)) = ι (t i (π v))
    rw [ti, coeπ, coeπ]
    exact DFunLike.congr_fun (hET i).eq v
  have hi (p : Module.End k W) (hp : IsIdempotentElem p) (hpt : ∀ i, Commute p (t i)) :
      p = 0 ∨ p = 1 := by
    let P := ι ∘ₗ p ∘ₗ π
    have hPP : IsIdempotentElem P := by
      ext v
      change ι (p (π (ι (p (π v))))) = ι (p (π v))
      rw [retr, show p (p (π v)) = p (π v) from DFunLike.congr_fun hp (π v)]
    have hEP : E * P = P := by
      ext v
      exact (LinearMap.IsIdempotentElem.mem_range_iff hE).mp (p (π v)).property
    have hPE : P * E = P := by
      ext v
      change ι (p (π (ι (π v)))) = ι (p (π v))
      rw [retr]
    have hPT (i : I) : Commute P (T i) := by
      apply LinearMap.ext
      intro v
      change ι (p (π (T i v))) = T i (ι (p (π v)))
      rw [pt, ← ti, show p (t i (π v)) = t i (p (π v)) from DFunLike.congr_fun (hpt i).eq (π v)]
    rcases hcorner P hPP hEP hPE hPT with h | h
    · left
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      have hh := DFunLike.congr_fun h (ι w)
      change ι (p (π (ι w))) = 0 at hh
      change ι (p w) = 0
      simpa only [retr] using hh
    · right
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      have hh := DFunLike.congr_fun h (ι w)
      change ι (p (π (ι w))) = ι (π (ι w)) at hh
      change ι (p w) = ι w
      simpa only [retr] using hh
  let s := π ∘ₗ S ∘ₗ ι
  have hs (i : I) : Commute s (t i) := by
    apply LinearMap.ext
    intro w
    change π (S (ι (t i w))) = t i (π (S (ι w)))
    rw [ti, ← pt, show S (T i (ι w)) = T i (S (ι w)) from DFunLike.congr_fun (hS i).eq _]
  have : Nontrivial W := Module.finrank_pos_iff.mp (show 0 < Module.finrank k W by change 0 < Module.finrank k E.range; omega)
  have heven : 2 ∣ Module.finrank k W := by change 2 ∣ Module.finrank k E.range; rw [hdim]; decide
  have htrace := trace_commuting_even t hi heven s hs
  calc
    _ = LinearMap.trace k V (ι ∘ₗ (π ∘ₗ S)) := rfl
    _ = LinearMap.trace k W ((π ∘ₗ S) ∘ₗ ι) := LinearMap.trace_comp_comm' _ _
    _ = 0 := htrace

end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module

variable {k : Type*} [Field k] {n : ℕ}

def tracePairForm (A : Mat k n) : Mat k n →ₗ[k] k :=
  Matrix.traceLinearMap (Fin n) k k ∘ₗ LinearMap.mulLeft k A

@[simp] theorem tracePairForm_apply (A X : Mat k n) : tracePairForm A X = (A * X).trace := rfl

theorem matrix_trace_dual (f : Mat k n →ₗ[k] k) :
    ∃ B : Mat k n, ∀ X, f X = (B * X).trace := by
  let B : Mat k n := fun i j => f (Matrix.single j i 1)
  have he : f = tracePairForm B := by
    apply (Matrix.stdBasis k (Fin n) (Fin n)).ext
    rintro ⟨i,j⟩
    rw [Matrix.stdBasis_eq_single, tracePairForm_apply, Matrix.trace_mul_single]
    simp [B]
  exact ⟨B, fun X => DFunLike.congr_fun he X⟩

theorem matrix_trace_ext {A B : Mat k n}
    (h : ∀ X, (A*X).trace = (B*X).trace) : A = B := by
  ext i j
  simpa [Matrix.trace_mul_single] using h (Matrix.single j i 1)

def adjUnit (u : (Mat k n)ˣ) : (EndMat k n)ˣ where
  val := LinearMap.mulRight k (↑u⁻¹ : Mat k n) * LinearMap.mulLeft k (↑u : Mat k n)
  inv := LinearMap.mulRight k (↑u : Mat k n) * LinearMap.mulLeft k (↑u⁻¹ : Mat k n)
  val_inv := by
    apply LinearMap.ext
    intro X
    change ↑u * (↑u⁻¹ * X * ↑u) * ↑u⁻¹ = X
    simp [mul_assoc]
  inv_val := by
    apply LinearMap.ext
    intro X
    change ↑u⁻¹ * (↑u * X * ↑u⁻¹) * ↑u = X
    simp [mul_assoc]

theorem adjUnit_apply (u : (Mat k n)ˣ) (X : Mat k n) :
    (↑(adjUnit u) : EndMat k n) X = ↑u * X * ↑u⁻¹ := rfl

theorem conj_fixed_iff (u : (Mat k n)ˣ) (X : Mat k n) :
    (↑u * X * ↑u⁻¹ = X) ↔ Commute X (↑u) := by
  constructor
  · intro h
    change X * ↑u = ↑u * X
    have hh := congrArg (fun Y : Mat k n => Y * (↑u : Mat k n)) h
    simpa [mul_assoc] using hh.symm
  · intro h
    calc
      _ = X * ↑u * ↑u⁻¹ := by rw [h.eq]
      _ = X := by simp

theorem trace_dual_commutes (u : (Mat k n)ˣ) (B : Mat k n)
    (h : ∀ X : Mat k n, (B*(↑u * X * ↑u⁻¹)).trace = (B*X).trace) :
    Commute B (↑u) := by
  have he : (↑u⁻¹ : Mat k n) * B * ↑u = B := by
    apply matrix_trace_ext
    intro X
    calc
      _ = (↑u⁻¹ * (B * (↑u * X))).trace := by rw [mul_assoc, mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm (↑u⁻¹ : Mat k n)]; simpa only [mul_assoc] using h X
  have hh := congrArg (fun Y : Mat k n => (↑u : Mat k n)*Y) he
  change B * ↑u = ↑u * B
  simpa only [← mul_assoc, Units.mul_inv, one_mul] using hh

theorem projection_rank_even_of_trace_zero [CharP k 2] (F : EndMat k n)
    (hid : ∀ X, F (F X) = F X) (ht : LinearMap.trace k _ F = 0) :
    linRank F % 2 = 0 := by
  have hf : IsIdempotentElem F := LinearMap.ext hid
  rw [hf.isProj_range.trace] at ht
  exact Nat.dvd_iff_mod_eq_zero.mp ((CharP.cast_eq_zero_iff k 2 _).mp ht)

theorem compression_rank_one {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (P X : Module.End k V) (hdim : Module.finrank k P.range = 1) :
    P * X * P = (LinearMap.trace k V (P * X)) • P := by
  let ι := P.range.subtype
  let π := P.rangeRestrict
  let s := π ∘ₗ X ∘ₗ ι
  obtain ⟨c, hc, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hdim s
  have ht : LinearMap.trace k V (P * X) = c := by
    calc
      _ = LinearMap.trace k V (ι ∘ₗ (π ∘ₗ X)) := rfl
      _ = LinearMap.trace k P.range s := LinearMap.trace_comp_comm' _ _
      _ = c := by rw [hc, map_smul, LinearMap.trace_id, hdim]; simp
  rw [ht]
  ext v
  have he := DFunLike.congr_fun hc (π v)
  exact congrArg (fun x : P.range => (x : V)) he

end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module

variable {k : Type*} [Field k] {n : ℕ}

private theorem trace_move (u : (EndMat k n)ˣ) (F Y : EndMat k n)
    (hc : Commute F ((↑u : EndMat k n))) :
    LinearMap.trace k _ (F * ((↑u : EndMat k n) * Y * (↑(u⁻¹) : EndMat k n))) = LinearMap.trace k _ (F * Y) := by
  calc
    _ = LinearMap.trace k _ ((↑u : EndMat k n) * (F * Y) * (↑(u⁻¹) : EndMat k n)) := by
      congr 1
      calc
        _ = (F * (↑u : EndMat k n)) * (Y * (↑(u⁻¹) : EndMat k n)) := by simp only [mul_assoc]
        _ = _ := by rw [hc.eq]; simp only [mul_assoc]
    _ = _ := LinearMap.trace_conj k _ _

private theorem mulLeft_conjugated (u : (Mat k n)ˣ) (X : Mat k n) :
    LinearMap.mulLeft k (↑u * X * ↑u⁻¹) =
      (↑(adjUnit u) : EndMat k n) * LinearMap.mulLeft k X * ↑(adjUnit u)⁻¹ := by
  apply LinearMap.ext
  intro Y
  change (↑u * X * ↑u⁻¹) * Y = ↑u * (X * (↑u⁻¹ * Y * ↑u)) * ↑u⁻¹
  simp [mul_assoc]

private theorem mulRight_conjugated (u : (Mat k n)ˣ) (X : Mat k n) :
    LinearMap.mulRight k (↑u * X * ↑u⁻¹) =
      (↑(adjUnit u) : EndMat k n) * LinearMap.mulRight k X * ↑(adjUnit u)⁻¹ := by
  apply LinearMap.ext
  intro Y
  change Y * ((↑u : Mat k n) * X * (↑(u⁻¹) : Mat k n)) = (↑u : Mat k n) * ((↑(u⁻¹) : Mat k n) * Y * (↑u : Mat k n) * X) * (↑(u⁻¹) : Mat k n)
  simp [mul_assoc]

private def leftForm (F : EndMat k n) : Mat k n →ₗ[k] k :=
  LinearMap.trace k _ ∘ₗ LinearMap.mulLeft k F ∘ₗ LinearMap.mul k (Mat k n)

private def rightForm (F : EndMat k n) : Mat k n →ₗ[k] k :=
  LinearMap.trace k _ ∘ₗ LinearMap.mulLeft k F ∘ₗ (LinearMap.mul k (Mat k n)).flip

private theorem leftForm_invariant (F : EndMat k n) (u : (Mat k n)ˣ)
    (hf : Commute F (↑(adjUnit u))) (X : Mat k n) :
    leftForm F (↑u * X * ↑u⁻¹) = leftForm F X := by
  change LinearMap.trace k _ (F * LinearMap.mulLeft k _) = _
  rw [mulLeft_conjugated]
  exact trace_move _ F _ hf

private theorem rightForm_invariant (F : EndMat k n) (u : (Mat k n)ˣ)
    (hf : Commute F (↑(adjUnit u))) (X : Mat k n) :
    rightForm F (↑u * X * ↑u⁻¹) = rightForm F X := by
  change LinearMap.trace k _ (F * LinearMap.mulRight k _) = _
  rw [mulRight_conjugated]
  exact trace_move _ F _ hf

variable {G : Type*} [Group G] [CharP k 2]

/-- Partial trace argument for a four-dimensional indecomposable summand. -/
theorem even_of_fourSplit_without_group_order [IsAlgClosed k]
    (ρ : Rep k G 5) (hSplit : FourSplit ρ)
    (F : EndMat k 5) (hF : TraceProjector F) (hEq : Equivariant ρ F) :
    linRank F % 2 = 0 := by
  classical
  obtain ⟨H, E, hE, hdim, hEcomm, hcorner⟩ := hSplit
  let e := (Matrix.toLinAlgEquiv' : Mat k 5 ≃ₐ[k] Module.End k (Fin 5 → k))
  let T (i : H) := e (ρ (i : G) : Mat k 5)
  have he : IsIdempotentElem (e E) := by
    change e E * e E = e E
    rw [← map_mul, hE]
  have hT (i : H) : Commute (e E) (T i) := (show Commute E (ρ (i : G) : Mat k 5) from hEcomm i).map e
  have corner (p : Module.End k (Fin 5 → k)) (hp : IsIdempotentElem p)
      (hEp : e E * p = p) (hpE : p * e E = p) (hc : ∀ i, Commute p (T i)) :
      p = 0 ∨ p = e E := by
    obtain ⟨Q, rfl⟩ := e.surjective p
    have hQ : Q * Q = Q := e.injective (by simpa only [map_mul] using (show e Q * e Q = e Q from hp))
    have hEQ : E * Q = Q := e.injective (by simpa only [map_mul] using hEp)
    have hQE : Q * E = Q := e.injective (by simpa only [map_mul] using hpE)
    have hQg (i : H) : Q * (ρ (i : G) : Mat k 5) = (ρ (i : G) : Mat k 5) * Q := by
      apply e.injective
      simpa only [map_mul] using (hc i).eq
    rcases hcorner Q hQ hEQ hQE hQg with rfl | rfl
    · exact Or.inl (map_zero e)
    · exact Or.inr rfl
  have hdim' : Module.finrank k (e E).range = 4 :=
    (matrix_rank_bridge E).trans hdim
  have vanish (B : Mat k 5) (hc : ∀ i : H, Commute B (ρ (i : G) : Mat k 5)) :
      (E*B).trace = 0 := by
    have h := corner_trace_zero T (e E) he hT corner hdim' (e B) (fun i => (hc i).map e)
    rw [← map_mul] at h
    exact (Matrix.trace_toLin'_eq (E*B)).symm.trans h
  have inv_zero (f : Mat k 5 →ₗ[k] k)
      (hf : ∀ (i : H) X, f (conj ρ i X) = f X) : f E = 0 := by
    obtain ⟨B,hB⟩ := matrix_trace_dual f
    have hc (i : H) : Commute B (ρ (i : G) : Mat k 5) := by
      apply trace_dual_commutes (ρ (i : G))
      intro X
      exact (hB _).symm.trans ((hf i X).trans (hB _))
    exact (hB E).trans ((Matrix.trace_mul_comm B E).trans (vanish B hc))
  let P := 1 - E
  let L : EndMat k 5 := LinearMap.mulLeft k P
  let R : EndMat k 5 := LinearMap.mulRight k P
  have hPc (i : H) : Commute P (ρ (i : G) : Mat k 5) := (Commute.one_left _).sub_left (hEcomm i)
  have hFc (i : H) : Commute F (↑(adjUnit (ρ (i : G)))) := LinearMap.ext (hEq (i : G))
  have hLc (i : H) : Commute L (↑(adjUnit (ρ (i : G)))) := by
    apply LinearMap.ext
    intro X
    change P * (↑(ρ (i : G)) * X * ↑(ρ (i : G))⁻¹) = ↑(ρ (i : G)) * (P * X) * ↑(ρ (i : G))⁻¹
    rw [← mul_assoc, ← mul_assoc, (hPc i).eq]; simp only [mul_assoc]
  have hleft := inv_zero (leftForm F) fun i X => leftForm_invariant F _ (hFc i) X
  have hright := inv_zero (rightForm (F*L)) fun i X => rightForm_invariant (F*L) _ ((hFc i).mul_left (hLc i)) X
  change LinearMap.trace k _ (F * LinearMap.mulLeft k E) = 0 at hleft
  change LinearMap.trace k _ ((F*L) * LinearMap.mulRight k E) = 0 at hright
  have hpdim : Module.finrank k (e P).range = 1 := by
    have hr := (e E).finrank_range_add_finrank_ker
    rw [LinearMap.IsIdempotentElem.ker_eq_range_one_sub he, Module.finrank_pi, Fintype.card_fin, hdim'] at hr
    change Module.finrank k (e (1-E)).range = 1
    rw [map_sub, map_one]
    omega
  have compress (X : Mat k 5) : P * X * P = (P*X).trace • P := by
    apply e.injective
    simp only [map_mul, map_smul]
    have h := compression_rank_one (e P) (e X) hpdim
    have ht : LinearMap.trace k _ (e P * e X) = (P*X).trace := by
      rw [← map_mul]; exact Matrix.trace_toLin'_eq _
    rwa [ht] at h
  have hLR : F * (L*R) = (tracePairForm P).smulRight (F P) := by
    apply LinearMap.ext
    intro X
    change F (P * (X * P)) = (P*X).trace • F P
    rw [← mul_assoc, compress, map_smul]
  have hfpc (i : H) : Commute (F P) (ρ (i : G) : Mat k 5) := by
    apply (conj_fixed_iff _ _).1
    change conj ρ i (F P) = F P
    rw [← hEq, show conj ρ i P = P from (conj_fixed_iff _ _).2 (hPc i)]
  have htr : LinearMap.trace k _ (F*(L*R)) = 0 := by
    rw [hLR, LinearMap.trace_smulRight, tracePairForm_apply]
    change ((1-E) * F P).trace = 0
    rw [sub_mul, one_mul, Matrix.trace_sub, hF.trace_zero, vanish (F P) hfpc, sub_zero]
  have splitL : LinearMap.mulLeft k E + L = 1 := by
    apply LinearMap.ext
    intro X
    change E * X + (1 - E) * X = X
    rw [sub_mul, one_mul]; abel
  have splitR : LinearMap.mulRight k E + R = 1 := by
    apply LinearMap.ext
    intro X
    change X * E + X * (1 - E) = X
    rw [mul_sub, mul_one]; abel
  apply projection_rank_even_of_trace_zero F hF.idem
  calc
    _ = LinearMap.trace k _ (F * (LinearMap.mulLeft k E + L)) := by rw [splitL, mul_one]
    _ = LinearMap.trace k _ (F*L) := by rw [mul_add, map_add, hleft, zero_add]
    _ = LinearMap.trace k _ ((F*L) * (LinearMap.mulRight k E + R)) := by rw [splitR, mul_one]
    _ = 0 := by rw [mul_add, map_add, hright, zero_add, mul_assoc, htr]

/-- The four-dimensional summand case with the signature of the original draft. -/
theorem even_of_fourSplit [IsAlgClosed k] [Fintype G]
    (ρ : Rep k G 5) (_hG : IsTwoGroup G) (hSplit : FourSplit ρ)
    (F : EndMat k 5) (hF : TraceProjector F) (hEq : Equivariant ρ F) :
    linRank F % 2 = 0 :=
  even_of_fourSplit_without_group_order ρ hSplit F hF hEq

end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section
open LinearMap Module

variable {k V U : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

/-- A split model for the homology of a square-zero endomorphism. -/
structure HomologyModel (D : Module.End k V) (U : Type*) [AddCommGroup U] [Module k U] where
  incl : U →ₗ[k] V
  proj : V →ₗ[k] U
  homotopy : Module.End k V
  retract : proj ∘ₗ incl = .id
  cycles : D ∘ₗ incl = 0
  boundaries : proj ∘ₗ D = 0
  decompose : D * homotopy + homotopy * D + incl ∘ₗ proj = 1

/-- Split the cycles from the boundaries over an arbitrary field. -/
theorem exists_homology_model [FiniteDimensional k V]
    (D : Module.End k V) (hD : D * D = 0) :
    ∃ (H : Submodule k D.ker), Nonempty (HomologyModel D H) ∧
        Module.finrank k H + 2 * Module.finrank k D.range = Module.finrank k V := by
  let L := D.range
  let K := D.ker
  have ds (x : V) : D (D x) = 0 := DFunLike.congr_fun hD x
  have leK : L ≤ K := by rintro x ⟨y,rfl⟩; exact ds y
  let j := Submodule.inclusion leK
  obtain ⟨b,hb⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  have bspec (l : L) : D (b l) = (l : V) := congrArg Subtype.val (DFunLike.congr_fun hb l)
  have hj : LinearMap.ker j = ⊥ := LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective leK)
  obtain ⟨l,hl⟩ := j.exists_leftInverse_of_injective hj
  have lspec (w : L) : l (j w) = w := DFunLike.congr_fun hl w
  let t : V →ₗ[k] K := (LinearMap.id - b ∘ₗ D.rangeRestrict).codRestrict K fun x => by
    change D (x - b (D.rangeRestrict x)) = 0
    rw [map_sub, bspec]; exact sub_self _
  have tk (x : K) : t (x : V) = x := by
    apply Subtype.ext
    change (x : V) - b (D.rangeRestrict x) = x
    have hz : D.rangeRestrict (x : V) = 0 := Subtype.ext x.property
    rw [hz, map_zero, sub_zero]
  let H := LinearMap.ker l
  let p : V →ₗ[k] H := (t - j ∘ₗ l ∘ₗ t).codRestrict H fun x => by
    change l (t x - j (l (t x))) = 0
    rw [map_sub, lspec, sub_self]
  let i : H →ₗ[k] V := K.subtype ∘ₗ H.subtype
  let s := b ∘ₗ l ∘ₗ t
  refine ⟨H, ⟨⟨i,p,s,?_,?_,?_,?_⟩⟩,?_⟩
  · apply LinearMap.ext
    intro w
    apply Subtype.ext
    change t ((w : K) : V) - j (l (t ((w : K) : V))) = (w : K)
    rw [tk, show l (w : K) = 0 from w.property, map_zero, sub_zero]
  · apply LinearMap.ext
    intro w
    exact (w : K).property
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    change t (D x) - j (l (t (D x))) = 0
    have htx : t (D x) = j (D.rangeRestrict x) := tk (j (D.rangeRestrict x))
    rw [htx, lspec, sub_self]
  · apply LinearMap.ext
    intro x
    change D (b (l (t x))) + b (l (t (D x))) +
      ((t x - j (l (t x)) : K) : V) = x
    have htx : t (D x) = j (D.rangeRestrict x) := tk (j (D.rangeRestrict x))
    rw [bspec, htx, lspec]
    change (l (t x) : V) + b (D.rangeRestrict x) +
      (x - b (D.rangeRestrict x) - (l (t x) : V)) = x
    abel
  · have hsurj : Function.Surjective l := fun x => ⟨j x,lspec x⟩
    have hlr := l.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hlr
    have hDr := D.finrank_range_add_finrank_ker
    change Module.finrank k l.ker + 2 * Module.finrank k L = Module.finrank k V
    change Module.finrank k L + Module.finrank k l.ker = Module.finrank k K at hlr
    change Module.finrank k L + Module.finrank k K = Module.finrank k V at hDr
    omega

namespace HomologyModel
variable {D : Module.End k V} (A : HomologyModel D U)

def reduce (F : Module.End k V) : Module.End k U := A.proj ∘ₗ F ∘ₗ A.incl

@[simp] theorem reduce_apply (F : Module.End k V) (x : U) : A.reduce F x = A.proj (F (A.incl x)) := rfl

theorem proj_incl (x : U) : A.proj (A.incl x) = x := DFunLike.congr_fun A.retract x
theorem D_incl (x : U) : D (A.incl x) = 0 := DFunLike.congr_fun A.cycles x
theorem proj_D (x : V) : A.proj (D x) = 0 := DFunLike.congr_fun A.boundaries x
theorem decompose_apply (x : V) :
    D (A.homotopy x) + A.homotopy (D x) + A.incl (A.proj x) = x :=
  DFunLike.congr_fun A.decompose x

theorem reduce_mul (F G : Module.End k V) (hf : Commute F D) (hg : Commute G D) :
    A.reduce (F*G) = A.reduce F * A.reduce G := by
  apply LinearMap.ext
  intro x
  let v := G (A.incl x)
  have dv : D v = 0 := by
    change D (G (A.incl x)) = 0
    rw [← show G (D (A.incl x)) = D (G (A.incl x)) from DFunLike.congr_fun hg.eq _, A.D_incl, map_zero]
  have hid := A.decompose_apply v
  rw [dv, map_zero, add_zero] at hid
  change A.proj (F v) = A.proj (F (A.incl (A.proj v)))
  calc
    _ = A.proj (F (D (A.homotopy v) + A.incl (A.proj v))) := by rw [hid]
    _ = _ := by
      rw [F.map_add, A.proj.map_add,
        show F (D (A.homotopy v)) = D (F (A.homotopy v)) from DFunLike.congr_fun hf.eq _,
        A.proj_D, zero_add]

theorem trace_reduce [CharP k 2] [FiniteDimensional k V] [FiniteDimensional k U]
    (F : Module.End k V) (hf : Commute F D) :
    LinearMap.trace k V F = LinearMap.trace k U (A.reduce F) := by
  have cancel : LinearMap.trace k V (F*(D*A.homotopy)) = LinearMap.trace k V (F*(A.homotopy*D)) := by
    rw [← mul_assoc, hf.eq, mul_assoc, LinearMap.trace_mul_comm k D (F*A.homotopy), mul_assoc]
  calc
    _ = LinearMap.trace k V (F*(D*A.homotopy + A.homotopy*D + A.incl ∘ₗ A.proj)) := by rw [A.decompose, mul_one]
    _ = LinearMap.trace k V (F*(A.incl ∘ₗ A.proj)) := by
      rw [mul_add, mul_add, map_add, map_add, cancel, CharTwo.add_self_eq_zero, zero_add]
    _ = _ := LinearMap.trace_comp_comm' A.proj (F ∘ₗ A.incl)

end HomologyModel
end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section
open LinearMap Module

variable {k V U : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  [AddCommGroup U] [Module k U]

theorem end_add_self (x : Module.End k V) : x+x=0 := by
  calc
    _ = (1+1 : k) • x := by rw [add_smul, one_smul]
    _ = _ := by rw [CharTwo.add_self_eq_zero, zero_smul]

/-- Difference between conjugation by an involution and the identity. -/
def endDiff (D : Module.End k V) : Module.End k (Module.End k V) :=
  LinearMap.mulRight k (1 + D) * LinearMap.mulLeft k D + LinearMap.mulRight k D

omit [CharP k 2] in
theorem endDiff_apply (D X : Module.End k V) :
    endDiff D X = D * X * (1+D) + X*D := rfl

omit [CharP k 2] in
theorem endDiff_conj (D X : Module.End k V) :
    endDiff D X = (1+D)*X*(1+D)-X := by rw [endDiff_apply]; noncomm_ring

theorem endDiff_cycle (D X : Module.End k V) (hs : D*D=0) :
    endDiff D X = 0 ↔ Commute X D := by
  have zz : (1+D)*(1+D)=1 := by
    calc
      _ = 1 + (D+D) + D*D := by noncomm_ring
      _ = _ := by rw [hs, end_add_self, add_zero, add_zero]
  rw [endDiff_conj, sub_eq_zero]
  constructor
  · intro h
    have hh := congrArg (fun T => T*(1+D)) h
    simp only [mul_assoc, zz, mul_one] at hh
    change X*D=D*X
    simpa only [add_mul, mul_add, one_mul, mul_one, add_right_inj] using hh.symm
  · intro h
    have h' : (1+D)*X = X*(1+D) := by simpa [add_mul, mul_add] using congrArg (fun v => X+v) h.eq.symm
    rw [h', mul_assoc, zz, mul_one]

namespace HomologyModel
variable {D : Module.End k V} (A : HomologyModel D U)

def upEnd : Module.End k U →ₗ[k] Module.End k V where
  toFun X := A.incl ∘ₗ X ∘ₗ A.proj
  map_add' X Y := by ext v; simp
  map_smul' c X := by ext v; simp

def downEnd : Module.End k V →ₗ[k] Module.End k U where
  toFun X := A.proj ∘ₗ X ∘ₗ A.incl
  map_add' X Y := by ext v; simp
  map_smul' c X := by ext v; simp

/-- Homology commutes with the endomorphism space for a single involution. -/
def endModel (hs : D*D=0) : HomologyModel (endDiff D) (Module.End k U) := by
  let p : Module.End k V := A.incl ∘ₗ A.proj
  let s := A.homotopy
  let z : Module.End k V := 1+D
  have nd : D*p=0 := by apply LinearMap.ext; intro x; exact A.D_incl _
  have dn : p*D=0 := by apply LinearMap.ext; intro x; change A.incl (A.proj (D x)) = 0; rw [A.proj_D, map_zero]
  have zd : z*D=D := by simp [z, add_mul, hs]
  have dz : D*z=D := by simp [z, mul_add, hs]
  have zz : z*z=1 := by
    calc
      _ = 1 + (D+D) + D*D := by dsimp [z]; noncomm_ring
      _ = _ := by rw [hs, end_add_self, add_zero, add_zero]
  let h : Module.End k (Module.End k V) :=
    LinearMap.mulRight k z * LinearMap.mulLeft k s + LinearMap.mulLeft k p * LinearMap.mulRight k s
  refine ⟨A.upEnd, A.downEnd, h, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro X
    apply LinearMap.ext
    intro u
    change A.proj (A.incl (X (A.proj (A.incl u)))) = X u
    rw [A.proj_incl, A.proj_incl]
  · apply LinearMap.ext
    intro X
    apply LinearMap.ext
    intro v
    change D (A.incl (X (A.proj (z v)))) + A.incl (X (A.proj (D v))) = 0
    rw [A.D_incl, A.proj_D, map_zero, map_zero, add_zero]
  · apply LinearMap.ext
    intro X
    apply LinearMap.ext
    intro u
    change A.proj (D (X (z (A.incl u))) + X (D (A.incl u))) = 0
    rw [map_add, A.proj_D, A.D_incl, map_zero, map_zero, add_zero]
  · apply LinearMap.ext
    intro X
    have cut : A.upEnd (A.downEnd X) = p * X * p := rfl
    change D*(s*X*z + p*(X*s))*z + (s*X*z + p*(X*s))*D +
      (s*(D*X*z + X*D)*z + p*((D*X*z + X*D)*s)) + A.upEnd (A.downEnd X) = X
    rw [cut]
    calc
      _ = (D*s)*X*(z*z) + (D*p)*(X*s)*z + s*X*(z*D) +
          p*X*(s*D) + (s*D)*X*(z*z) + s*X*(D*z) +
          (p*D)*X*z*s + p*X*(D*s) + p*X*p := by noncomm_ring
      _ = (D*s+s*D)*X + p*X*(D*s+s*D+p) := by
        rw [zz, zd, dz, nd, dn]
        simp only [zero_mul, add_zero, mul_one]
        calc
          _ = ((D*s+s*D)*X+p*X*(D*s+s*D+p)) + (s*X*D+s*X*D) := by noncomm_ring
          _ = _ := by rw [end_add_self, add_zero]
      _ = X := by
        have eq : D*s+s*D+p=1 := A.decompose
        rw [eq, mul_one, ← add_mul, eq, one_mul]

theorem reduce_end_trace_eq [FiniteDimensional k V] [FiniteDimensional k U]
    (hs : D*D=0) (F : Module.End k (Module.End k V)) (hc : Commute F (endDiff D)) :
    LinearMap.trace k _ F = LinearMap.trace k _ ((A.endModel hs).reduce F) :=
  (A.endModel hs).trace_reduce F hc

/-- A trace-zero output on the cycles descends to a trace-zero output on homology. -/
theorem reduced_output_trace [FiniteDimensional k V] [FiniteDimensional k U]
    (hs : D*D=0) (F : Module.End k (Module.End k V)) (hc : Commute F (endDiff D))
    (hf : ∀ X, LinearMap.trace k V (F X) = 0) (X : Module.End k U) :
    LinearMap.trace k U ((A.endModel hs).reduce F X) = 0 := by
  let M := A.endModel hs
  have cyc : endDiff D (F (A.upEnd X)) = 0 := by
    rw [← show F (endDiff D (A.upEnd X)) = endDiff D (F (A.upEnd X)) from DFunLike.congr_fun hc.eq _,
      show endDiff D (A.upEnd X) = 0 from M.D_incl X, map_zero]
  exact (A.trace_reduce _ ((endDiff_cycle D _ hs).mp cyc)).symm.trans (hf _)

end HomologyModel
end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section
open LinearMap Module Matrix

variable {k V U : Type*} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
  [AddCommGroup U] [Module k U]

omit [CharP k 2] in
/-- Every trace-zero output on a one-dimensional space vanishes. -/
theorem one_dim_trace_detects [FiniteDimensional k V] (h1 : Module.finrank k V = 1)
    (X : Module.End k V) (ht : LinearMap.trace k V X = 0) : X = 0 := by
  obtain ⟨a,ha,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h1 X
  rw [ha, map_smul, LinearMap.trace_id, h1] at ht
  have haz : a = 0 := by simpa using ht
  rw [ha, haz, zero_smul]

theorem trace_zero_of_homology_one [FiniteDimensional k V]
    (D : Module.End k V) (hs : D*D=0)
    (h1 : Module.finrank k V = 2 * Module.finrank k D.range + 1)
    (F : Module.End k (Module.End k V)) (hc : Commute F (endDiff D))
    (hf : ∀ X, LinearMap.trace k V (F X) = 0) : LinearMap.trace k _ F = 0 := by
  obtain ⟨H,⟨A⟩,hd⟩ := exists_homology_model D hs
  have hd1 : Module.finrank k H = 1 := by omega
  have hz : (A.endModel hs).reduce F = 0 :=
    LinearMap.ext fun X => one_dim_trace_detects hd1 _ (A.reduced_output_trace hs F hc hf X)
  rw [A.reduce_end_trace_eq hs F hc, hz, map_zero]

namespace HomologyModel
variable {D : Module.End k V} (A : HomologyModel D U)

omit [CharP k 2] in
theorem reduce_one : A.reduce (1 : Module.End k V) = 1 := by
  apply LinearMap.ext
  exact A.proj_incl

theorem reduced_kills_one (hs : D*D=0) (F : Module.End k (Module.End k V))
    (hc : Commute F (endDiff D)) (hf : F 1 = 0) :
    (A.endModel hs).reduce F 1 = 0 := by
  let z : Module.End k V := 1+D
  have zz : z*z=1 := by
    calc
      _ = 1+(D+D)+D*D := by dsimp [z]; noncomm_ring
      _ = _ := by rw [end_add_self, hs, add_zero, add_zero]
  have zd : z*D=D := by simp [z,add_mul,hs]
  have h : endDiff D (A.homotopy*z) + A.upEnd 1 = 1 := by
    change D*(A.homotopy*z)*z + (A.homotopy*z)*D + A.incl ∘ₗ A.proj = 1
    rw [mul_assoc D, mul_assoc A.homotopy, zz, mul_one, mul_assoc, zd]
    exact A.decompose
  have hz := congrArg (fun T => A.downEnd (F T)) h
  have hc' : F (endDiff D (A.homotopy*z)) = endDiff D (F (A.homotopy*z)) :=
    DFunLike.congr_fun hc.eq _
  change A.downEnd (F (A.upEnd 1)) = 0
  simpa only [map_add, hc', show A.downEnd (endDiff D (F (A.homotopy*z)))=0 from
    (A.endModel hs).proj_D _, zero_add, hf, map_zero] using hz

end HomologyModel

/-- An involution with two Jordan blocks of size two detects all odd summands
in dimension five. The involution need only belong to the image. -/
theorem weakBenson5_of_rankTwo {G : Type*} [Group G] (ρ : Rep k G 5) (g : G)
    (hi : (ρ g)^2=1) (hr : ((ρ g : Mat k 5)-1).rank=2) : WeakBenson ρ := by
  let e := (Matrix.toLinAlgEquiv' : Mat k 5 ≃ₐ[k] Module.End k (Fin 5 → k))
  let D := e ((ρ g : Mat k 5)-1)
  have hi' : (ρ g : Mat k 5) * (ρ g : Mat k 5)=1 := by
    simpa only [sq, Units.val_mul, Units.val_one] using congrArg Units.val hi
  have hs : D*D=0 := by
    change e _ * e _ = 0
    rw [← map_mul]
    have dbl (Y : Mat k 5) : Y+Y=0 := by ext i j; simp [CharTwo.add_self_eq_zero]
    have hn : ((ρ g : Mat k 5)-1)*((ρ g : Mat k 5)-1)=0 := by
      calc
        _ = (ρ g : Mat k 5)*(ρ g : Mat k 5) + 1 - ((ρ g : Mat k 5)+(ρ g : Mat k 5)) := by noncomm_ring
        _ = _ := by rw [hi', dbl, dbl, sub_zero]
    rw [hn,map_zero]
  have dz : 1+D=e (ρ g : Mat k 5) := by dsimp [D]; rw [map_sub,map_one]; abel
  have hInv : (ρ g)⁻¹ = ρ g := by
    apply inv_eq_of_mul_eq_one_left
    simpa only [sq] using hi
  intro F hF hEq
  let J := e.toLinearEquiv.conj F
  have J_apply (X : Mat k 5) : J (e X) = e (F X) := by simp [J, LinearEquiv.conj_apply]
  have hDiff (X : Mat k 5) : endDiff D (e X) = e (conj ρ g X - X) := by
    rw [endDiff_conj, dz]
    simp only [conj,hInv,map_sub,map_mul]
  have hJ : Commute J (endDiff D) := by
    apply LinearMap.ext
    intro Y
    obtain ⟨X,rfl⟩ := e.surjective Y
    change J (endDiff D (e X)) = endDiff D (J (e X))
    rw [hDiff, J_apply, J_apply, hDiff, map_sub, hEq]
  have htr (Y : Module.End k (Fin 5 → k)) : LinearMap.trace k _ (J Y) = 0 := by
    obtain ⟨X,rfl⟩ := e.surjective Y
    rw [J_apply]
    exact (Matrix.trace_toLin'_eq _).trans (hF.trace_zero X)
  have h1 : Module.finrank k (Fin 5 → k) = 2 * Module.finrank k D.range + 1 := by
    have hr' : Module.finrank k D.range = 2 :=
      (matrix_rank_bridge ((ρ g : Mat k 5) - 1)).trans hr
    rw [Module.finrank_pi, Fintype.card_fin, hr']
  apply projection_rank_even_of_trace_zero F hF.idem
  exact (LinearMap.trace_conj' F e.toLinearEquiv).symm.trans (trace_zero_of_homology_one D hs h1 J hJ htr)

end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module

theorem involutive_power {M : Type*} [Monoid M] {a : M} (ha : a ≠ 1)
    {m : ℕ} (hm : a^(2^m) = 1) : ∃ t : ℕ, a^t ≠ 1 ∧ (a^t)^2 = 1 := by
  induction m with
  | zero => simp [ha] at hm
  | succ m ih =>
    by_cases h : a^(2^m) = 1
    · exact ih h
    · exact ⟨2^m,h,by rw [← pow_mul, ← pow_succ 2 m]; exact hm⟩

variable {k G : Type*} [Field k] [Group G]

theorem exists_nontrivial_image (ρ : Rep k G 5) (hi : Indecomp ρ) : ∃ g, ρ g ≠ 1 := by
  by_contra! h
  let E : Mat k 5 := Matrix.single 0 0 1
  have he : E*E=E := by simp [E]
  have hc (g : G) : E*(ρ g : Mat k 5)=(ρ g : Mat k 5)*E := by simp [h g]
  rcases hi E he hc with hh | hh
  · have eq := congrFun (congrFun hh 0) 0
    simp [E] at eq
  · have eq := congrFun (congrFun hh 1) 1
    simp [E] at eq

theorem isPGroup_of_twoGroup [Fintype G] (hg : IsTwoGroup G) : IsPGroup 2 G := by
  obtain ⟨m,hm⟩ := hg
  exact IsPGroup.of_card ((Nat.card_eq_fintype_card).trans hm)

theorem exists_involution_in_image [Fintype G] (ρ : Rep k G 5) (hg : IsTwoGroup G)
    (hi : Indecomp ρ) : ∃ g, ρ g ≠ 1 ∧ (ρ g)^2=1 := by
  obtain ⟨a,ha⟩ := exists_nontrivial_image ρ hi
  obtain ⟨m,hm⟩ := isPGroup_of_twoGroup hg a
  obtain ⟨t,ht,ht2⟩ := involutive_power ha (by rw [← map_pow,hm,map_one] : (ρ a)^(2^m)=1)
  exact ⟨a^t,by rwa [map_pow],by rwa [map_pow]⟩

theorem rank_one_or_two [CharP k 2] (u : (Mat k 5)ˣ) (hu : u ≠ 1) (hs : u^2=1) :
    ((u : Mat k 5)-1).rank=1 ∨ ((u : Mat k 5)-1).rank=2 := by
  let N := (u : Mat k 5)-1
  have hn : N ≠ 0 := fun h => hu (Units.ext (sub_eq_zero.mp h))
  have hs' : (u : Mat k 5)*(u : Mat k 5)=1 := by
    simpa only [sq,Units.val_mul,Units.val_one] using congrArg Units.val hs
  have dbl (Y : Mat k 5) : Y+Y=0 := by ext i j; simp [CharTwo.add_self_eq_zero]
  have hnn : N*N=0 := by
    calc
      _ = (u : Mat k 5)*u+1-((u : Mat k 5)+u) := by dsimp [N]; noncomm_ring
      _ = _ := by rw [hs',dbl,dbl,sub_zero]
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero hnn
  rw [Fintype.card_fin] at hr
  have hz : N.rank ≠ 0 := by
    intro h
    let e := (Matrix.toLinAlgEquiv' : Mat k 5 ≃ₐ[k] Module.End k (Fin 5 → k))
    have hz' : Module.finrank k (e N).range = 0 := (matrix_rank_bridge N).trans h
    have hb : (e N).range = ⊥ := Submodule.finrank_eq_zero.mp hz'
    exact hn (e.injective ((LinearMap.range_eq_bot.mp hb).trans (map_zero e).symm))
  change N.rank=1 ∨ N.rank=2
  omega

end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}

def extendRep (K : Type*) [Field K] [Algebra k K] {G : Type*} [Group G]
    (ρ : Rep k G n) : Rep K G n :=
  (Units.map ((algebraMap k K).mapMatrix (m := Fin n)).toMonoidHom).comp ρ

private def scalarMat : Mat k n →ₗ[k] Mat K n :=
  (Algebra.linearMap k K).mapMatrix

theorem scalarMat_apply (X : Mat k n) :
    scalarMat (K := K) X = (algebraMap k K).mapMatrix X := rfl

private theorem scalarMat_basis (i : Fin n × Fin n) :
    scalarMat (k := k) (K := K) (Matrix.stdBasis k _ _ i) = Matrix.stdBasis K _ _ i := by
  obtain ⟨i,j⟩ := i
  rw [Matrix.stdBasis_eq_single,Matrix.stdBasis_eq_single]
  change (Matrix.single i j (1:k)).map (algebraMap k K) = _
  rw [Matrix.map_single, map_one]

private theorem matrix_coord (X : Mat k n) (i : Fin n × Fin n) :
    (Matrix.stdBasis k _ _).repr X i = X i.1 i.2 := by
  let b := Matrix.stdBasis k (Fin n) (Fin n)
  have he : b.coord i = Matrix.entryLinearMap k k i.1 i.2 := by
    apply b.ext
    rintro ⟨p,q⟩
    obtain ⟨s,t⟩ := i
    change b.repr (b (p,q)) (s,t) = b (p,q) s t
    rw [b.repr_self, show b (p,q) = _ from Matrix.stdBasis_eq_single k p q,
      Finsupp.single_apply, Matrix.single_apply]
    simp only [Prod.mk.injEq]
  exact DFunLike.congr_fun he X

/-- Scalar extension in the two standard matrix bases. -/
def extendOperator (K : Type*) [Field K] [Algebra k K] (F : EndMat k n) : EndMat K n :=
  (Matrix.stdBasis K _ _).constr K fun i => scalarMat (F (Matrix.stdBasis k _ _ i))

private theorem extendOperator_scalar (F : EndMat k n) (X : Mat k n) :
    extendOperator K F (scalarMat X) = scalarMat (F X) := by
  have he : (extendOperator K F).restrictScalars k ∘ₗ scalarMat =
      scalarMat ∘ₗ F := by
    apply (Matrix.stdBasis k (Fin n) (Fin n)).ext
    intro i
    change extendOperator K F (scalarMat _) = _
    rw [scalarMat_basis]
    exact (Matrix.stdBasis K _ _).constr_basis K _ i
  exact DFunLike.congr_fun he X

private theorem basis_scalar_ext {W : Type*} [AddCommGroup W] [Module K W]
    {f g : Mat K n →ₗ[K] W} (h : ∀ X : Mat k n, f (scalarMat X) = g (scalarMat X)) :
    f = g := by
  apply (Matrix.stdBasis K (Fin n) (Fin n)).ext
  intro i
  rw [← scalarMat_basis (k := k) (K := K) i]
  exact h _

theorem weakBenson_of_scalar_extension [CharP k 2] [CharP K 2]
    {G : Type*} [Group G] (ρ : Rep k G n) (h : WeakBenson (extendRep K ρ)) :
    WeakBenson ρ := by
  intro F hF hEq
  let J := extendOperator K F
  have compatible (X : Mat k n) : J (scalarMat X) = scalarMat (F X) := extendOperator_scalar F X
  have hJJ : J ∘ₗ J = J := by
    apply basis_scalar_ext (k := k)
    intro X
    change J (J (scalarMat X)) = J (scalarMat X)
    rw [compatible,compatible,hF.idem]
  have htr : Matrix.traceLinearMap (Fin n) K K ∘ₗ J = 0 := by
    apply basis_scalar_ext (k := k)
    intro X
    change (J (scalarMat X)).trace = 0
    rw [compatible]
    exact (AddMonoidHom.map_trace (algebraMap k K) (F X)).symm.trans (by rw [hF.trace_zero, map_zero])
  have hJF : TraceProjector J := by
    refine ⟨DFunLike.congr_fun hJJ, ?_, DFunLike.congr_fun htr⟩
    have hone : scalarMat (k := k) (K := K) (1 : Mat k n) = 1 := (algebraMap k K).mapMatrix.map_one
    rw [← hone,compatible,hF.kills_one,map_zero]
  have conjCompat (g : G) (X : Mat k n) :
      conj (extendRep K ρ) g (scalarMat X) = scalarMat (conj ρ g X) := by
    change _ = (algebraMap k K).mapMatrix (_ * _ * _)
    rw [map_mul,map_mul]
    rfl
  have hJEq : Equivariant (extendRep K ρ) J := by
    intro g X
    let A : EndMat K n := ↑(adjUnit (extendRep K ρ g))
    have he : J ∘ₗ A = A ∘ₗ J := by
      apply basis_scalar_ext (k := k)
      intro Y
      change J (conj _ g (scalarMat Y)) = conj _ g (J (scalarMat Y))
      rw [conjCompat,compatible,compatible,conjCompat,hEq]
    exact DFunLike.congr_fun he X
  have hev := h J hJF hJEq
  have hj : IsIdempotentElem J := hJJ
  have htJ : LinearMap.trace K _ J = 0 := by
    rw [hj.isProj_range.trace]
    exact (CharP.cast_eq_zero_iff K 2 _).2 (Nat.dvd_iff_mod_eq_zero.mpr hev)
  have transfer : algebraMap k K (LinearMap.trace k _ F) = LinearMap.trace K _ J := by
    let b := Matrix.stdBasis k (Fin n) (Fin n)
    let B := Matrix.stdBasis K (Fin n) (Fin n)
    rw [LinearMap.trace_eq_matrix_trace k b,LinearMap.trace_eq_matrix_trace K B,
      AddMonoidHom.map_trace]
    congr 1
    ext i j
    simp only [Matrix.map_apply, LinearMap.toMatrix_apply]
    change algebraMap k K (b.repr (F (b j)) i) = B.repr (J (B j)) i
    rw [matrix_coord, matrix_coord, ← scalarMat_basis (k := k) (K := K), compatible]
    rfl
  apply projection_rank_even_of_trace_zero F hF.idem
  apply (algebraMap k K).injective
  rw [transfer,htJ,map_zero]

end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module

variable {k : Type*} [Field k] {n : ℕ} {G : Type*} [Group G]

def commutant (ρ : Rep k G n) : Subalgebra k (Mat k n) :=
  Subalgebra.centralizer k (Set.range fun g => (ρ g : Mat k n))

theorem mem_commutant (ρ : Rep k G n) (X : Mat k n) :
    X ∈ commutant ρ ↔ ∀ g, Commute X (ρ g : Mat k n) := by
  rw [commutant, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h g
    exact (h _ ⟨g,rfl⟩).symm
  · rintro h _ ⟨g,rfl⟩
    exact (h g).eq.symm

/-- An intertwiner annihilating the image of a nonzero matrix belongs
to the Jacobson radical of the commutant of an indecomposable. -/
theorem annihilator_mem_radical (ρ : Rep k G n) (hi : Indecomp ρ)
    (N : Mat k n) (hn : N ≠ 0) (X : commutant ρ) (hXN : (X : Mat k n)*N = 0) :
    X ∈ Ring.jacobson (commutant ρ) := by
  let e := (Matrix.toLinAlgEquiv' : Mat k n ≃ₐ[k] Module.End k (Fin n → k))
  let T (g : G) := e (ρ g : Mat k n)
  have noIdem (p : Module.End k (Fin n → k)) (hp : IsIdempotentElem p)
      (hc : ∀ i, Commute p (T i)) : p = 0 ∨ p = 1 := by
    obtain ⟨Q,rfl⟩ := e.surjective p
    have hQ : Q*Q=Q := e.injective (by simpa only [map_mul] using hp.eq)
    have hC (g : G) : Q * (ρ g : Mat k n) = (ρ g : Mat k n)*Q :=
      e.injective (by simpa only [map_mul] using (hc g).eq)
    rcases hi Q hQ hC with rfl | rfl
    · exact .inl (map_zero e)
    · exact .inr (map_one e)
  obtain ⟨v,hv⟩ : ∃ v, e N v ≠ 0 := by
    by_contra! h
    exact hn (e.injective ((LinearMap.ext h).trans (map_zero e).symm))
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro Y
  let P := Y*X
  have hPN : (P : Mat k n)*N = 0 := by
    change (Y : Mat k n)*X*N=0
    rw [mul_assoc,hXN,mul_zero]
  have hc (g : G) : Commute (e (P : Mat k n)) (T g) :=
    (((mem_commutant ρ _).mp P.property) g).map e
  have nil := commuting_nilpotent_of_nonzero_kernel T noIdem (e (P : Mat k n)) hc hv
    (show e _ (e N v) = 0 from DFunLike.congr_fun
      (show e (P : Mat k n)*e N=0 by rw [← map_mul,hPN,map_zero]) v)
  have hnil : IsNilpotent P := by
    obtain ⟨m,hm⟩ := nil
    refine ⟨m,Subtype.ext (e.injective ?_)⟩
    change e ((P : Mat k n)^m)=e 0
    simpa only [map_pow,map_zero] using hm
  obtain ⟨Z,hZ⟩ := hnil.isUnit_add_one.exists_left_inv
  refine ⟨Z, ?_⟩
  change Z * Y * X + Z - 1 = 0
  apply sub_eq_zero.mpr
  simpa only [P,mul_add,mul_one,mul_assoc] using hZ

variable {K : Type*} [Field K] [Algebra k K]

def extendedIdeal (A : Subalgebra k (Mat k n)) (J : Ideal A) :
    Submodule K (Mat K n) :=
  Submodule.span K ((fun a : A => (algebraMap k K).mapMatrix (a : Mat k n)) '' (J : Set A))

private theorem extendedIdeal_mul (A : Subalgebra k (Mat k n)) (I J : Ideal A) :
    extendedIdeal (K := K) A I * extendedIdeal A J ≤ extendedIdeal A (I*J) := by
  rw [extendedIdeal,extendedIdeal,Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
  exact Submodule.subset_span ⟨a*b, Ideal.mul_mem_mul ha hb,map_mul _ _ _⟩

theorem nilpotent_of_extended_radical (A : Subalgebra k (Mat k n)) (E : Mat K n)
    (he : E ∈ extendedIdeal A (Ring.jacobson A)) : IsNilpotent E := by
  let _ : IsArtinianRing A := IsArtinianRing.of_finite k A
  let J := Ring.jacobson A
  obtain ⟨m,hm⟩ := (IsSemiprimaryRing.isNilpotent (R := A))
  have powmem (j : ℕ) : E^j ∈ extendedIdeal A (J^j) := by
    induction j with
    | zero =>
      rw [pow_zero,Submodule.pow_zero]
      exact Submodule.subset_span ⟨1,by simp, (algebraMap k K).mapMatrix.map_one⟩
    | succ j ih =>
      rw [pow_succ,Submodule.pow_succ]
      exact extendedIdeal_mul A _ _ (Submodule.mul_mem_mul ih he)
  have hn := powmem m
  change J^m=0 at hm
  rw [hm] at hn
  have hz : extendedIdeal (K := K) A 0 ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    change a = 0 at ha
    subst a
    exact (Submodule.mem_bot _).mpr (map_zero _)
  exact ⟨m,(Submodule.mem_bot _).mp (hz hn)⟩

end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem coeff_mul_right (f : K →ₗ[k] k) (E : Mat K n) (T : Mat k n) :
    f.mapMatrix (E*(algebraMap k K).mapMatrix T) = f.mapMatrix E * T := by
  ext i j
  change f (∑ l, E i l * algebraMap k K (T l j)) = ∑ l, f (E i l) * T l j
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  simpa [Algebra.smul_def,mul_comm] using f.map_smul (T l j) (E i l)

theorem coeff_mul_left (f : K →ₗ[k] k) (T : Mat k n) (E : Mat K n) :
    f.mapMatrix ((algebraMap k K).mapMatrix T*E) = T*f.mapMatrix E := by
  ext i j
  change f (∑ l, algebraMap k K (T i l) * E l j) = ∑ l, T i l * f (E l j)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro l _
  simpa [Algebra.smul_def] using f.map_smul (T i l) (E l j)

/-- Each matrix involves finitely many basis coefficients of the extension field. -/
theorem finite_coeff_expansion (E : Mat K n) :
    ∃ (S : Finset (Basis.ofVectorSpaceIndex k K)) (b : Basis.ofVectorSpaceIndex k K → K)
      (f : Basis.ofVectorSpaceIndex k K → K →ₗ[k] k),
    E = ∑ i ∈ S, b i • (algebraMap k K).mapMatrix ((f i).mapMatrix E) := by
  classical
  let b := Basis.ofVectorSpace k K
  let S := Finset.univ.biUnion fun ij : Fin n × Fin n => (b.repr (E ij.1 ij.2)).support
  refine ⟨S, b, b.coord, ?_⟩
  ext p q
  rw [Matrix.sum_apply]
  have sub : (b.repr (E p q)).support ⊆ S := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨(p,q), Finset.mem_univ _, hi⟩
  have h := b.linearCombination_repr (E p q)
  rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ sub
    (fun i a => a • b i) (by simp)] at h
  change E p q = ∑ i ∈ S, b i * algebraMap k K (b.repr (E p q) i)
  simpa only [Algebra.smul_def,mul_comm] using h.symm

end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module

variable {k K G : Type*} [Field k] [Field K] [Algebra k K] [Group G] {n : ℕ}

private theorem coefficients_commute (ρ : Rep k G n) (E : Mat K n)
    (hc : ∀ g, Commute E (extendRep K ρ g : Mat K n)) (f : K →ₗ[k] k) :
    f.mapMatrix E ∈ commutant ρ := by
  apply (mem_commutant ρ _).mpr
  intro g
  change _ * _ = _ * _
  rw [← coeff_mul_right,← coeff_mul_left]
  exact congrArg f.mapMatrix (hc g).eq

/-- A common one-dimensional scalar action of the commutant gives absolute
indecomposability. Here it is recorded as multiplication on a nonzero matrix. -/
theorem indecomp_extend_of_scalar_action (ρ : Rep k G n) (hρ : Indecomp ρ)
    (N : Mat k n) (hn : N ≠ 0)
    (hline : ∀ X ∈ commutant ρ, ∃ c : k, X*N=c • N) : Indecomp (extendRep K ρ) := by
  let ι : Mat k n →+* Mat K n := (algebraMap k K).mapMatrix
  have sm (c : k) : ι (c • N) = (algebraMap k K c) • ι N := by
    ext i j
    exact map_mul (algebraMap k K) c (N i j)
  have zero_idem (E : Mat K n) (hi : IsIdempotentElem E)
      (hc : ∀ g, Commute E (extendRep K ρ g : Mat K n)) (he : E*ι N=0) : E=0 := by
    apply hi.eq_zero_of_isNilpotent
    apply nilpotent_of_extended_radical (commutant ρ)
    obtain ⟨S,b,f,hs⟩ := finite_coeff_expansion (k := k) E
    rw [hs]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    let x : commutant ρ := ⟨(f i).mapMatrix E,coefficients_commute ρ E hc _⟩
    have hx : (x : Mat k n)*N=0 := by
      change ((f i).mapMatrix E)*N=0
      rw [← coeff_mul_right]
      exact (congrArg (f i).mapMatrix he).trans (map_zero _)
    exact Submodule.subset_span ⟨x,annihilator_mem_radical ρ hρ N hn x hx,rfl⟩
  intro E hEE hE
  have hc : ∀ g, Commute E (extendRep K ρ g : Mat K n) := hE
  obtain ⟨S,b,f,hs⟩ := finite_coeff_expansion (k := k) E
  obtain ⟨c,hc'⟩ : ∃ c : K, E * ι N = c • ι N := by
    choose c hem using fun i => hline _ (coefficients_commute ρ E hc (f i))
    refine ⟨∑ i ∈ S, b i * algebraMap k K (c i), ?_⟩
    conv_lhs => rw [hs]
    rw [Finset.sum_mul,Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    change (b i • ι _) * ι N = _
    rw [smul_mul_assoc,← map_mul,hem,sm,smul_smul]
  by_cases hz : c=0
  · exact Or.inl (zero_idem E hEE hc (by simpa [hz] using hc'))
  · have fix : E*ι N=ι N := by
      apply smul_right_injective (Mat K n) hz
      calc
        c • (E*ι N) = E*(c • ι N) := (mul_smul_comm _ _ _).symm
        _ = E*(E*ι N) := by rw [← hc']
        _ = E*ι N := by rw [← mul_assoc,hEE]
        _ = c • ι N := hc'
    have one : 1-E=0 := zero_idem (1-E) (show IsIdempotentElem E from hEE).one_sub
      (fun g => (Commute.one_left _).sub_left (hc g)) (by rw [sub_mul,one_mul,fix,sub_self])
    exact Or.inr (sub_eq_zero.mp one).symm

/-- If the image contains an operator whose difference from the identity has
rank one, the image of that difference supplies the required line. -/
theorem indecomp_extend_of_rank_one (ρ : Rep k G n) (hi : Indecomp ρ) (g : G)
    (hr : ((ρ g : Mat k n)-1).rank=1) : Indecomp (extendRep K ρ) := by
  let N := (ρ g : Mat k n)-1
  let e := (Matrix.toLinAlgEquiv' : Mat k n ≃ₐ[k] Module.End k (Fin n → k))
  have hd : Module.finrank k (e N).range=1 := (matrix_rank_bridge N).trans hr
  have hN : N ≠ 0 := by
    intro h
    have hb : (e N).range = ⊥ := LinearMap.range_eq_bot.mpr ((congrArg e h).trans (map_zero e))
    rw [hb, finrank_bot] at hd
    exact Nat.zero_ne_one hd
  apply indecomp_extend_of_scalar_action ρ hi N hN
  intro X hX
  have hx : Commute X N := ((mem_commutant ρ X).mp hX g).sub_right (Commute.one_right _)
  have hxn := hx.map e
  have inv (w : Fin n → k) (hm : w ∈ (e N).range) : e X w ∈ (e N).range := by
    obtain ⟨v,rfl⟩ := hm
    exact ⟨e X v,(DFunLike.congr_fun hxn.eq v).symm⟩
  let r := (e X).restrict inv
  obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd r
  refine ⟨c,e.injective ?_⟩
  rw [map_mul,map_smul]
  apply LinearMap.ext
  intro v
  exact congrArg Subtype.val (DFunLike.congr_fun hc ((e N).rangeRestrict v))

end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section

/-- Descent from the algebraic closure in dimension five. -/
theorem descent_dim5 {k G : Type*} [Field k] [CharP k 2] [Group G] [Fintype G]
    (ρ : Rep k G 5) (hG : IsTwoGroup G) (hρ : Indecomp ρ)
    (hClosure : ∀ σ : Rep (AlgebraicClosure k) G 5, Indecomp σ → WeakBenson σ) :
    WeakBenson ρ := by
  obtain ⟨g, hg, hs⟩ := exists_involution_in_image ρ hG hρ
  rcases rank_one_or_two (ρ g) hg hs with h1 | h2
  · apply weakBenson_of_scalar_extension (K := AlgebraicClosure k)
    exact hClosure _ (indecomp_extend_of_rank_one ρ hρ g h1)
  · exact weakBenson5_of_rankTwo ρ g hs h2

end
end WeakBensonDim5


/-! Experimental patch for central_reduction. Not yet compiler-verified. -/
namespace WeakBensonDim5
noncomputable section
open LinearMap Module Matrix

theorem noRankTwo_of_odd_projector
    {k G : Type*} [Field k] [CharP k 2] [Group G]
    (ρ : Rep k G 5) (F : EndMat k 5)
    (hF : TraceProjector F) (hEq : Equivariant ρ F)
    (hOdd : linRank F % 2 ≠ 0) : NoRankTwo ρ := by
  intro g hg hr
  exact hOdd (weakBenson5_of_rankTwo ρ g hg hr F hF hEq)

section HomologyReduction
variable {k V U : Type*} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

namespace HomologyModel
variable {D : Module.End k V} (A : HomologyModel D U)

set_option maxHeartbeats 0 in
theorem reduce_end_mul_both
    (hs : D * D = 0)
    (F : Module.End k (Module.End k V))
    (hF : Commute F (endDiff D))
    (C B : Module.End k V)
    (hC : Commute C D) (hB : Commute B D)
    (hEq : ∀ X, F (C * X * B) = C * F X * B) :
    ∀ X : Module.End k U,
      (A.endModel hs).reduce F (A.reduce C * X * A.reduce B) =
        A.reduce C * ((A.endModel hs).reduce F X) * A.reduce B := by
  let M := A.endModel hs
  let L : Module.End k (Module.End k V) :=
    LinearMap.mulRight k B * LinearMap.mulLeft k C
  have hBD : B * (1 + D) = (1 + D) * B := by
    rw [mul_add, add_mul, mul_one, one_mul, hB.eq]
  have hL : Commute L (endDiff D) := by
    apply LinearMap.ext
    intro X
    change C * endDiff D X * B = endDiff D (C * X * B)
    symm
    calc
      _ = D * (C * X * B) * (1 + D) + (C * X * B) * D := endDiff_apply _ _
      _ = (D * C) * X * (B * (1 + D)) + C * X * (B * D) := by noncomm_ring
      _ = (C * D) * X * ((1 + D) * B) + C * X * (D * B) := by
        rw [← hC.eq, hBD, hB.eq]
      _ = C * (D * X * (1 + D) + X * D) * B := by noncomm_ring
      _ = C * endDiff D X * B := by rw [endDiff_apply]
  have hFL : Commute F L := by
    apply LinearMap.ext
    intro X
    exact hEq X
  have hred (X : Module.End k U) :
      M.reduce L X = A.reduce C * X * A.reduce B := by
    have hu : Commute (A.upEnd X) D :=
      (endDiff_cycle D (A.upEnd X) hs).mp (M.D_incl X)
    have hcu : Commute (C * A.upEnd X) D := by
      change (C * A.upEnd X) * D = D * (C * A.upEnd X)
      calc
        _ = C * (A.upEnd X * D) := mul_assoc _ _ _
        _ = C * (D * A.upEnd X) := by rw [hu.eq]
        _ = (C * D) * A.upEnd X := (mul_assoc _ _ _).symm
        _ = (D * C) * A.upEnd X := by rw [hC.eq]
        _ = _ := mul_assoc _ _ _
    change A.reduce (C * A.upEnd X * B) = _
    rw [A.reduce_mul _ _ hcu hB, A.reduce_mul _ _ hC hu]
    have hx : A.reduce (A.upEnd X) = X := M.proj_incl X
    rw [hx]
  have he := congrArg M.reduce hFL.eq
  rw [M.reduce_mul F L hF hL, M.reduce_mul L F hL hF] at he
  intro X
  have hx := DFunLike.congr_fun he X
  change M.reduce F (M.reduce L X) = M.reduce L (M.reduce F X) at hx
  rw [hred X, hred (M.reduce F X)] at hx
  exact hx

theorem reduced_projector_idem
    (hs : D * D = 0)
    (F : Module.End k (Module.End k V))
    (hc : Commute F (endDiff D))
    (hi : ∀ X, F (F X) = F X) :
    ∀ X, (A.endModel hs).reduce F ((A.endModel hs).reduce F X) =
      (A.endModel hs).reduce F X := by
  have hff : F * F = F := LinearMap.ext hi
  have h := (A.endModel hs).reduce_mul F F hc hc
  rw [hff] at h
  intro X
  exact DFunLike.congr_fun h.symm X

set_option maxHeartbeats 0 in
theorem trace_zero_of_second_involution
    [FiniteDimensional k V] [FiniteDimensional k U]
    (hs : D * D = 0)
    (F : Module.End k (Module.End k V))
    (hF : Commute F (endDiff D))
    (ht : ∀ X, LinearMap.trace k V (F X) = 0)
    (C B : Module.End k V)
    (hC : Commute C D) (hB : Commute B D)
    (hEq : ∀ X, F (C * X * B) = C * F X * B)
    (E : Module.End k U)
    (hCE : A.reduce C = 1 + E)
    (hBE : A.reduce B = 1 + E)
    (hE : E * E = 0)
    (hdim : Module.finrank k U = 2 * Module.finrank k E.range + 1) :
    LinearMap.trace k (Module.End k V) F = 0 := by
  let Q := (A.endModel hs).reduce F
  have hQeq (X : Module.End k U) :
      Q ((1 + E) * X * (1 + E)) = (1 + E) * Q X * (1 + E) := by
    have h := A.reduce_end_mul_both hs F hF C B hC hB hEq X
    rw [hCE, hBE] at h
    exact h
  have hQ : Commute Q (endDiff E) := by
    apply LinearMap.ext
    intro X
    change Q (endDiff E X) = endDiff E (Q X)
    calc
      _ = Q ((1 + E) * X * (1 + E)) - Q X := by rw [endDiff_conj, map_sub]
      _ = (1 + E) * Q X * (1 + E) - Q X := by rw [hQeq]
      _ = _ := (endDiff_conj E (Q X)).symm
  have htQ (X : Module.End k U) : LinearMap.trace k U (Q X) = 0 :=
    A.reduced_output_trace hs F hF ht X
  exact (A.reduce_end_trace_eq hs F hF).trans
    (trace_zero_of_homology_one E hE hdim Q hQ htQ)

end HomologyModel
end HomologyReduction
end
end WeakBensonDim5

/-! Diagnostics: send back all errors and axiom reports. -/

open WeakBensonDim5

namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module

/-- A nontrivial central involution in the faithful image (not necessarily in G itself). -/
theorem exists_central_image_involution
    {k G : Type*} [Field k] [Group G] [Fintype G]
    (ρ : Rep k G 5) (hG : IsTwoGroup G) (hρ : Indecomp ρ) :
    ∃ z : G, ρ z ≠ 1 ∧ (ρ z)^2 = 1 ∧
      ∀ g : G, Commute (ρ g : Mat k 5) (ρ z : Mat k 5) := by
  classical
  let P := ρ.range
  letI : Finite P := Finite.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
  obtain ⟨g, hg⟩ := exists_nontrivial_image ρ hρ
  letI : Nontrivial P := ⟨⟨ρ.rangeRestrict g, 1, fun h => hg (congrArg Subtype.val h)⟩⟩
  have hp : IsPGroup 2 P := (isPGroup_of_twoGroup hG).of_surjective
    ρ.rangeRestrict ρ.rangeRestrict_surjective
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Nontrivial (Subgroup.center P) := hp.center_nontrivial
  obtain ⟨c, hc⟩ := exists_ne (1 : Subgroup.center P)
  have hc' : (c : P) ≠ 1 := fun h => hc (Subtype.ext h)
  obtain ⟨m, hm⟩ := hp (c : P)
  obtain ⟨t, ht, ht2⟩ := involutive_power hc' hm
  let d : Subgroup.center P := c^t
  obtain ⟨z, hz⟩ := ρ.rangeRestrict_surjective (d : P)
  have hz' : ρ z = ((d : P) : (Mat k 5)ˣ) := congrArg Subtype.val hz
  refine ⟨z, ?_, ?_, ?_⟩
  · intro h
    apply ht
    apply Subtype.ext
    change ((d : P) : (Mat k 5)ˣ) = 1
    exact hz'.symm.trans h
  · rw [hz']
    exact congrArg Subtype.val ht2
  · intro a
    have h := (Subgroup.mem_center_iff.mp d.property) (ρ.rangeRestrict a)
    have h' := congrArg Subtype.val h
    have h'' := congrArg Units.val h'
    rw [hz']
    first | exact h'' | exact h''.symm

section ReducedAction
variable {k V U G : Type*} [Field k] [CharP k 2] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

namespace HomologyModel
variable {D : Module.End k V} (A : HomologyModel D U)

/-- The induced action on homology, as a multiplicative homomorphism. -/
def reducedAction (R : G →* Module.End k V)
    (hR : ∀ g, Commute (R g) D) : G →* Module.End k U where
  toFun g := A.reduce (R g)
  map_one' := by rw [map_one, A.reduce_one]
  map_mul' g h := by rw [map_mul, A.reduce_mul _ _ (hR g) (hR h)]

/-- In dimension 3 a nonidentity involution has square-zero part of rank one. -/
theorem rank_one_of_nontrivial_square_zero [FiniteDimensional k U]
    (E : Module.End k U) (hs : E*E = 0) (hn : E ≠ 0)
    (hd : Module.finrank k U = 3) : Module.finrank k E.range = 1 := by
  have hle : E.range ≤ E.ker := by
    rintro x ⟨y,rfl⟩
    exact DFunLike.congr_fun hs y
  have hdim := E.finrank_range_add_finrank_ker
  have hmon := Submodule.finrank_mono hle
  have hne : Module.finrank k E.range ≠ 0 := by
    intro h
    exact hn (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h))
  omega

set_option maxHeartbeats 0 in
/-- If the action on the three-dimensional homology is nontrivial,
    the trace of the original equivariant operator is zero. -/
theorem trace_zero_of_nontrivial_reduced_action
    [FiniteDimensional k V] [FiniteDimensional k U]
    (hs : D*D = 0) (hd : Module.finrank k U = 3)
    (R : G →* Module.End k V) (hG : IsPGroup 2 G)
    (hR : ∀ g, Commute (R g) D)
    (F : Module.End k (Module.End k V)) (hF : Commute F (endDiff D))
    (ht : ∀ X, LinearMap.trace k V (F X) = 0)
    (hEq : ∀ g X, F (R g * X * R g⁻¹) = R g * F X * R g⁻¹)
    (hn : ∃ g, A.reduce (R g) ≠ 1) :
    LinearMap.trace k (Module.End k V) F = 0 := by
  let S := A.reducedAction R hR
  obtain ⟨a, ha⟩ := hn
  have ha' : S a ≠ 1 := ha
  obtain ⟨m, hm⟩ := hG a
  obtain ⟨t, ht1, ht2⟩ := involutive_power ha'
    (by rw [← map_pow, hm, map_one] : (S a)^(2^m) = 1)
  let g := a^t
  have hg1 : S g ≠ 1 := by simpa only [g, map_pow] using ht1
  have hg2 : (S g)^2 = 1 := by simpa only [g, map_pow] using ht2
  have hgg : S g * S g = 1 := by simpa only [sq] using hg2
  have hginv : S g⁻¹ * S g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hsame : S g⁻¹ = S g := by
    calc
      S g⁻¹ = S g⁻¹ * (S g * S g) := by rw [hgg, mul_one]
      _ = (S g⁻¹ * S g) * S g := (mul_assoc _ _ _).symm
      _ = S g := by rw [hginv, one_mul]
  let E := S g - 1
  have hE : E*E = 0 := by
    calc
      E*E = S g * S g + 1 - (S g + S g) := by dsimp [E]; noncomm_ring
      _ = 0 := by rw [hgg, end_add_self, end_add_self, sub_zero]
  have hEn : E ≠ 0 := fun h => hg1 (sub_eq_zero.mp h)
  have hr := rank_one_of_nontrivial_square_zero E hE hEn hd
  have hdim : Module.finrank k U = 2 * Module.finrank k E.range + 1 := by omega
  have hCE : A.reduce (R g) = 1 + E := by
    change S g = 1 + (S g - 1)
    abel
  have hBE : A.reduce (R g⁻¹) = 1 + E := by
    change S g⁻¹ = 1 + E
    rw [hsame]
    exact hCE
  exact A.trace_zero_of_second_involution hs F hF ht (R g) (R g⁻¹)
    (hR g) (hR g⁻¹) (hEq g) E hCE hBE hE hdim

end HomologyModel
end ReducedAction
end
end WeakBensonDim5


/-! Round 3: connect the abstract homology lemmas to the original representation. -/
namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module

section MatrixAction
variable {k G : Type*} [Field k] [Group G]

/-- The original representation acting on column vectors. -/
def matrixAction (ρ : Rep k G 5) : G →* Module.End k (Fin 5 → k) where
  toFun g := Matrix.toLinAlgEquiv' (ρ g : Mat k 5)
  map_one' := by rw [map_one, Units.val_one, map_one]
  map_mul' g h := by rw [map_mul, Units.val_mul, map_mul]

/-- The square-zero candidate associated to an involution. -/
def matrixDiff (ρ : Rep k G 5) (z : G) : Module.End k (Fin 5 → k) :=
  Matrix.toLinAlgEquiv' ((ρ z : Mat k 5) - 1)

theorem matrixAction_sub_one (ρ : Rep k G 5) (z : G) :
    matrixDiff ρ z = matrixAction ρ z - 1 := by
  change Matrix.toLinAlgEquiv' ((ρ z : Mat k 5) - 1) =
    Matrix.toLinAlgEquiv' (ρ z : Mat k 5) - 1
  rw [map_sub, map_one]

theorem matrixDiff_square_zero [CharP k 2] (ρ : Rep k G 5) (z : G)
    (hz : (ρ z)^2 = 1) : matrixDiff ρ z * matrixDiff ρ z = 0 := by
  rw [matrixAction_sub_one]
  let R := matrixAction ρ
  have hz' : (ρ z : Mat k 5) * (ρ z : Mat k 5) = 1 := by
    simpa only [sq, Units.val_mul, Units.val_one] using congrArg Units.val hz
  have hR : R z * R z = 1 := by
    change Matrix.toLinAlgEquiv' (ρ z : Mat k 5) *
      Matrix.toLinAlgEquiv' (ρ z : Mat k 5) = 1
    rw [← map_mul, hz', map_one]
  change (R z - 1) * (R z - 1) = 0
  calc
    (R z - 1) * (R z - 1) = (1 - R z) - (R z - 1) := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hR]
    _ = -(R z - 1) - (R z - 1) := by
      rw [neg_sub]
    _ = -(R z - 1) + -(R z - 1) := sub_eq_add_neg _ _
    _ = 0 := end_add_self _

theorem matrixAction_commute_diff (ρ : Rep k G 5) (z g : G)
    (hc : Commute (ρ g : Mat k 5) (ρ z : Mat k 5)) :
    Commute (matrixAction ρ g) (matrixDiff ρ z) := by
  rw [matrixAction_sub_one]
  have he : Commute (matrixAction ρ g) (matrixAction ρ z) := by
    change Matrix.toLinAlgEquiv' (ρ g : Mat k 5) *
      Matrix.toLinAlgEquiv' (ρ z : Mat k 5) =
      Matrix.toLinAlgEquiv' (ρ z : Mat k 5) *
      Matrix.toLinAlgEquiv' (ρ g : Mat k 5)
    rw [← map_mul, ← map_mul, hc.eq]
  change matrixAction ρ g * (matrixAction ρ z - 1) =
    (matrixAction ρ z - 1) * matrixAction ρ g
  rw [mul_sub, sub_mul, mul_one, one_mul, he.eq]

end MatrixAction

section CentralBridge
variable {k G : Type*} [Field k] [CharP k 2] [Group G]

set_option maxHeartbeats 0 in
/-- An odd trace projector forces trivial action on the rank-one homology. -/
theorem odd_projector_trivial_reduced_action
    [Fintype G] (ρ : Rep k G 5) (hG : IsTwoGroup G)
    (F : EndMat k 5) (hF : TraceProjector F) (hEq : Equivariant ρ F)
    (hOdd : linRank F % 2 ≠ 0)
    (z : G) (hz : (ρ z)^2 = 1)
    (hc : ∀ g, Commute (ρ g : Mat k 5) (ρ z : Mat k 5))
    {U : Type*} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
    (A : HomologyModel (matrixDiff ρ z) U) (hd : Module.finrank k U = 3) :
    ∀ g, A.reduce (matrixAction ρ g) = 1 := by
  let e := (Matrix.toLinAlgEquiv' : Mat k 5 ≃ₐ[k] Module.End k (Fin 5 → k))
  let D := matrixDiff ρ z
  let R := matrixAction ρ
  let J := e.toLinearEquiv.conj F
  have hs : D * D = 0 := matrixDiff_square_zero ρ z hz
  have dz : 1 + D = e (ρ z : Mat k 5) := by
    change 1 + e ((ρ z : Mat k 5) - 1) = e (ρ z : Mat k 5)
    rw [map_sub, map_one]
    abel
  have hInv : (ρ z)⁻¹ = ρ z := by
    apply inv_eq_of_mul_eq_one_left
    simpa only [sq] using hz
  have J_apply (X : Mat k 5) : J (e X) = e (F X) := by
    simp [J, LinearEquiv.conj_apply]
  have hDiff (X : Mat k 5) : endDiff D (e X) = e (conj ρ z X - X) := by
    rw [endDiff_conj, dz]
    simp only [conj, hInv, map_sub, map_mul]
  have hJ : Commute J (endDiff D) := by
    apply LinearMap.ext
    intro Y
    obtain ⟨X,rfl⟩ := e.surjective Y
    change J (endDiff D (e X)) = endDiff D (J (e X))
    rw [hDiff, J_apply, J_apply, hDiff, map_sub, hEq]
  have htr (Y : Module.End k (Fin 5 → k)) : LinearMap.trace k _ (J Y) = 0 := by
    obtain ⟨X,rfl⟩ := e.surjective Y
    rw [J_apply]
    exact (Matrix.trace_toLin'_eq _).trans (hF.trace_zero X)
  have hR : ∀ g, Commute (R g) D := fun g => matrixAction_commute_diff ρ z g (hc g)
  have hJEq : ∀ g Y, J (R g * Y * R g⁻¹) = R g * J Y * R g⁻¹ := by
    intro g Y
    obtain ⟨X,rfl⟩ := e.surjective Y
    have hinv : ρ g⁻¹ = (ρ g)⁻¹ := map_inv ρ g
    change J (e (ρ g : Mat k 5) * e X * e (ρ g⁻¹ : Mat k 5)) =
      e (ρ g : Mat k 5) * J (e X) * e (ρ g⁻¹ : Mat k 5)
    rw [hinv, ← map_mul, ← map_mul, J_apply, J_apply, ← map_mul, ← map_mul]
    exact congrArg e (hEq g X)
  intro g
  by_contra hn
  have hzero : LinearMap.trace k (Module.End k (Fin 5 → k)) J = 0 :=
    A.trace_zero_of_nontrivial_reduced_action hs hd R (isPGroup_of_twoGroup hG)
      hR J hJ htr hJEq ⟨g, hn⟩
  exact hOdd (projection_rank_even_of_trace_zero F hF.idem
    ((LinearMap.trace_conj' F e.toLinearEquiv).symm.trans hzero))

set_option maxHeartbeats 0 in
/-- The central rank-one involution and its three-dimensional trivial homology
    exist for every hypothetical odd projector. No algebraic closure needed. -/
theorem central_reduction_homology
    [Fintype G] (ρ : Rep k G 5) (hG : IsTwoGroup G) (hρ : Indecomp ρ)
    (F : EndMat k 5) (hF : TraceProjector F) (hEq : Equivariant ρ F)
    (hOdd : linRank F % 2 ≠ 0) :
    ∃ z : G, (ρ z)^2 = 1 ∧ ((ρ z : Mat k 5) - 1).rank = 1 ∧
      (∀ g, Commute (ρ g : Mat k 5) (ρ z : Mat k 5)) ∧
      ∃ (H : Submodule k (matrixDiff ρ z).ker) (A : HomologyModel (matrixDiff ρ z) H),
        Module.finrank k H = 3 ∧ ∀ g, A.reduce (matrixAction ρ g) = 1 := by
  obtain ⟨z, hn, hz, hc⟩ := exists_central_image_involution ρ hG hρ
  have hNo := noRankTwo_of_odd_projector ρ F hF hEq hOdd
  have hr : ((ρ z : Mat k 5) - 1).rank = 1 :=
    (rank_one_or_two (ρ z) hn hz).resolve_right (hNo z hz)
  obtain ⟨H, ⟨A⟩, hdim⟩ := exists_homology_model (matrixDiff ρ z)
    (matrixDiff_square_zero ρ z hz)
  have hr' : Module.finrank k (matrixDiff ρ z).range = 1 :=
    (matrix_rank_bridge ((ρ z : Mat k 5) - 1)).trans hr
  have hv : Module.finrank k (Fin 5 → k) = 5 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hd : Module.finrank k H = 3 := by omega
  exact ⟨z, hz, hr, hc, H, A, hd,
    odd_projector_trivial_reduced_action ρ hG F hF hEq hOdd z hz hc A hd⟩

end CentralBridge

section Flag
variable {k V U G : Type*} [Field k] [CharP k 2] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]

namespace HomologyModel
variable {D : Module.End k V} (A : HomologyModel D U)

/-- A trivial induced action means the difference on cycles lies in boundaries. -/
theorem difference_mem_range_of_reduce_one (T : Module.End k V)
    (hT : Commute T D) (hr : A.reduce T = 1)
    (x : V) (hx : D x = 0) : T x - x ∈ D.range := by
  have hx' := A.decompose_apply x
  rw [hx, map_zero, add_zero] at hx'
  have hc : T (D (A.homotopy x)) = D (T (A.homotopy x)) :=
    DFunLike.congr_fun hT.eq _
  have hp : A.proj (T (A.incl (A.proj x))) = A.proj x := by
    have h := DFunLike.congr_fun hr (A.proj x)
    exact h
  have hTx : T x = D (T (A.homotopy x)) + T (A.incl (A.proj x)) := by
    calc
      T x = T (D (A.homotopy x) + A.incl (A.proj x)) := congrArg T hx'.symm
      _ = _ := by rw [map_add, hc]
  have hD : D (T (A.incl (A.proj x))) = 0 := by
    rw [← show T (D (A.incl (A.proj x))) = D (T (A.incl (A.proj x))) from
      DFunLike.congr_fun hT.eq _, A.D_incl, map_zero]
  have ht := A.decompose_apply (T (A.incl (A.proj x)))
  rw [hD, map_zero, add_zero, hp] at ht
  refine ⟨T (A.homotopy x) + A.homotopy (T (A.incl (A.proj x))) - A.homotopy x, ?_⟩
  calc
    _ = D (T (A.homotopy x)) + D (A.homotopy (T (A.incl (A.proj x)))) -
      D (A.homotopy x) := by rw [map_sub, map_add]
    _ = (D (T (A.homotopy x)) +
      (D (A.homotopy (T (A.incl (A.proj x)))) + A.incl (A.proj x))) -
      (D (A.homotopy x) + A.incl (A.proj x)) := by abel
    _ = T x - x := by rw [ht, hx', ← hTx]

end HomologyModel
end Flag
end
end WeakBensonDim5


/-! Round 4: rank-one fixed line and an explicit adapted coordinate system. -/
namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module

section AdaptedCoordinates
variable {k V U G : Type*} [Field k] [CharP k 2]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup U] [Module k U] [FiniteDimensional k U]

/-- A square-zero endomorphism of a one-dimensional space vanishes. -/
theorem square_zero_eq_zero_of_finrank_one
    (D : Module.End k V) (hs : D * D = 0)
    (hd : Module.finrank k V = 1) : D = 0 := by
  have hle : D.range ≤ D.ker := by
    rintro x ⟨y, rfl⟩
    exact DFunLike.congr_fun hs y
  have hdim := D.finrank_range_add_finrank_ker
  have hmon := Submodule.finrank_mono hle
  have hz : Module.finrank k D.range = 0 := by omega
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)

/-- A 2-group acts trivially on every one-dimensional module in characteristic 2. -/
theorem one_dim_twoGroup_action [Group G]
    (R : G →* Module.End k V) (hG : IsPGroup 2 G)
    (hd : Module.finrank k V = 1) (g : G) : R g = 1 := by
  by_contra hn
  obtain ⟨m, hm⟩ := hG g
  have hp : (R g)^(2^m) = 1 := by rw [← map_pow, hm, map_one]
  obtain ⟨t, ht, ht2⟩ := involutive_power hn hp
  let T := (R g)^t
  have hT : T * T = 1 := by simpa only [T, sq] using ht2
  let D := T - 1
  have hs : D * D = 0 := by
    calc
      D * D = (1 - T) - (T - 1) := by
        dsimp only [D]
        rw [sub_mul, one_mul, mul_sub, mul_one, hT]
      _ = -(T - 1) - (T - 1) := by rw [neg_sub]
      _ = -(T - 1) + -(T - 1) := sub_eq_add_neg _ _
      _ = 0 := end_add_self _
  exact ht (sub_eq_zero.mp (square_zero_eq_zero_of_finrank_one D hs hd))

/-- The rank-one image of a central difference is pointwise fixed. -/
theorem rank_one_range_fixed [Group G]
    (D : Module.End k V) (hd : Module.finrank k D.range = 1)
    (R : G →* Module.End k V) (hG : IsPGroup 2 G)
    (hc : ∀ g, Commute (R g) D) (g : G) (x : V) :
    R g (D x) = D x := by
  have inv (g : G) (w : V) (hw : w ∈ D.range) : R g w ∈ D.range := by
    obtain ⟨v, rfl⟩ := hw
    exact ⟨R g v, (DFunLike.congr_fun (hc g).eq v).symm⟩
  let S : G →* Module.End k D.range := {
    toFun := fun g => (R g).restrict (inv g)
    map_one' := by
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      change R 1 (w : V) = (w : V)
      rw [map_one] <;> rfl
    map_mul' := by
      intro g h
      apply LinearMap.ext
      intro w
      apply Subtype.ext
      change R (g * h) (w : V) = R g (R h (w : V))
      rw [map_mul] <;> rfl }
  have he := one_dim_twoGroup_action S hG hd g
  exact congrArg Subtype.val (DFunLike.congr_fun he (D.rangeRestrict x))

/-- Every boundary is a scalar multiple of any nonzero boundary. -/
theorem rank_one_range_eq_smul
    (D : Module.End k V) (hd : Module.finrank k D.range = 1)
    (y : V) (hy : D y ≠ 0) (w : V) (hw : w ∈ D.range) :
    ∃ c : k, w = c • D y := by
  let v : D.range := D.rangeRestrict y
  have hv : v ≠ 0 := fun h => hy (congrArg Subtype.val h)
  let L : k →ₗ[k] D.range := {
    toFun := fun c => c • v
    map_add' := fun a b => add_smul a b v
    map_smul' := by intro a b; simp [smul_smul] }
  have hLi : Function.Injective L := by
    intro a b hab
    have h : (a - b) • v = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr hab
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hv)
  have he : Module.finrank k k = Module.finrank k D.range := by
    rw [Module.finrank_self, hd]
  have hLs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hLi
  obtain ⟨c, hc⟩ := hLs ⟨w, hw⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

/-- Three middle coordinates in the ordering (x,u₁,u₂,u₃,y). -/
def middleCoord (k : Type*) [Field k] : (Fin 5 → k) →ₗ[k] (Fin 3 → k) where
  toFun x i := x ⟨i.val + 1, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

#eval "CHECKPOINT before 2104: adaptedMap"

/-- The explicit coordinate map determined by y and a basis of the homology. -/
def adaptedMap {D : Module.End k V} (A : HomologyModel D U)
    (b : (Fin 3 → k) ≃ₗ[k] U) (y : V) : (Fin 5 → k) →ₗ[k] V where
  toFun x := x 0 • D y + A.incl (b (middleCoord k x)) + x 4 • y
  map_add' x x' := by
    simp only [Pi.add_apply, map_add, add_smul] <;> abel
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, map_smul, smul_add, smul_smul] <;> rfl

#eval "CHECKPOINT before 2114: adaptedMap_injective"

set_option maxHeartbeats 0 in
/-- The adapted coordinate map is a linear equivalence in dimension five. -/
theorem adaptedMap_injective {D : Module.End k V} (A : HomologyModel D U)
    (hs : D * D = 0) (b : (Fin 3 → k) ≃ₗ[k] U)
    (y : V) (hy : D y ≠ 0) : Function.Injective (adaptedMap A b y) := by
  let L := adaptedMap A b y
  have hD (x : Fin 5 → k) : D (L x) = x 4 • D y := by
    change D (x 0 • D y + A.incl (b (middleCoord k x)) + x 4 • y) = _
    rw [map_add, map_add, map_smul, A.D_incl,
      show D (D y) = 0 from DFunLike.congr_fun hs y, smul_zero,
      zero_add, map_smul, zero_add]
  have hP (x : Fin 5 → k) : A.proj (L x) = b (middleCoord k x) + x 4 • A.proj y := by
    change A.proj (x 0 • D y + A.incl (b (middleCoord k x)) + x 4 • y) = _
    rw [map_add, map_add, map_smul, A.proj_D, smul_zero,
      zero_add, A.proj_incl, map_smul]
  intro x x' h
  have h4 : x 4 = x' 4 := by
    have hh := congrArg D h
    change D (L x) = D (L x') at hh
    rw [hD, hD] at hh
    have hz : (x 4 - x' 4) • D y = 0 := by rw [sub_smul, hh, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hy)
  have hm : middleCoord k x = middleCoord k x' := by
    have hh := congrArg A.proj h
    change A.proj (L x) = A.proj (L x') at hh
    rw [hP, hP, h4] at hh
    exact b.injective (add_right_cancel hh)
  change x 0 • D y + A.incl (b (middleCoord k x)) + x 4 • y =
    x' 0 • D y + A.incl (b (middleCoord k x')) + x' 4 • y at h
  rw [h4, hm] at h
  have hh := add_right_cancel (add_right_cancel h)
  have hz : (x 0 - x' 0) • D y = 0 := by rw [sub_smul, hh, sub_self]
  have h0 := sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hy)
  funext i
  fin_cases i
  · exact h0
  · exact congrFun hm 0
  · exact congrFun hm 1
  · exact congrFun hm 2
  · exact h4

#eval "CHECKPOINT before 2154: exists_adapted_coordinates"

set_option maxHeartbeats 0 in
theorem exists_adapted_coordinates {D : Module.End k V} (A : HomologyModel D U)
    (hs : D * D = 0) (hr : Module.finrank k D.range = 1)
    (hv : Module.finrank k V = 5) (hu : Module.finrank k U = 3) :
    ∃ (y : V) (b : (Fin 3 → k) ≃ₗ[k] U) (e : (Fin 5 → k) ≃ₗ[k] V),
      D y ≠ 0 ∧ ∀ x, e x = adaptedMap A b y x := by
  have hn : D ≠ 0 := by
    intro h
    have hb : D.range = ⊥ := LinearMap.range_eq_bot.mpr h
    rw [hb, finrank_bot] at hr
    omega
  have hex : ∃ y, D y ≠ 0 := by
    by_contra h
    push_neg at h
    apply hn
    apply LinearMap.ext
    intro y
    exact h y
  obtain ⟨y, hy⟩ := hex
  let b := (Module.finBasisOfFinrankEq k U hu).equivFun.symm
  let L := adaptedMap A b y
  have hi : Function.Injective L := adaptedMap_injective A hs b y hy
  have hd : Module.finrank k (Fin 5 → k) = Module.finrank k V := by
    rw [Module.finrank_pi, Fintype.card_fin, hv]
  let e := LinearEquiv.ofBijective L ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  exact ⟨y, b, e, hy, fun x => rfl⟩

end AdaptedCoordinates
end
end WeakBensonDim5


/-! Round 5: block form and transport under change of basis. -/
namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module

section ChangeBasis
variable {k G : Type*} [Field k] [CharP k 2] [Group G]

#eval "CHECKPOINT before 2195: coordinateUnit"

/-- The matrix unit corresponding to an invertible coordinate map. -/
def coordinateUnit (e : (Fin 5 → k) ≃ₗ[k] (Fin 5 → k)) : (Mat k 5)ˣ where
  val := Matrix.toLinAlgEquiv'.symm e.toLinearMap
  inv := Matrix.toLinAlgEquiv'.symm e.symm.toLinearMap
  val_inv := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul, map_one, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    exact e.apply_symm_apply x
  inv_val := by
    apply Matrix.toLinAlgEquiv'.injective
    rw [map_mul, map_one, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply x

#eval "CHECKPOINT before 2212: coordinateRep"

/-- Conjugate the representation by the matrix whose columns are the new basis. -/
def coordinateRep (ρ : Rep k G 5) (u : (Mat k 5)ˣ) : Rep k G 5 where
  toFun g := u⁻¹ * ρ g * u
  map_one' := by simp
  map_mul' g h := by simp [mul_assoc]

#eval "CHECKPOINT before 2217: coordinateAction_intertwines"

theorem coordinateAction_intertwines (ρ : Rep k G 5)
    (e : (Fin 5 → k) ≃ₗ[k] (Fin 5 → k)) (g : G) (x : Fin 5 → k) :
    e (matrixAction (coordinateRep ρ (coordinateUnit e)) g x) =
      matrixAction ρ g (e x) := by
  have h : e.toLinearMap * matrixAction (coordinateRep ρ (coordinateUnit e)) g =
      matrixAction ρ g * e.toLinearMap := by
    change e.toLinearMap * Matrix.toLinAlgEquiv'
      ((↑((coordinateUnit e)⁻¹) : Mat k 5) * (ρ g : Mat k 5) *
        (coordinateUnit e : Mat k 5)) =
      Matrix.toLinAlgEquiv' (ρ g : Mat k 5) * e.toLinearMap
    change e.toLinearMap * Matrix.toLinAlgEquiv'
      (Matrix.toLinAlgEquiv'.symm e.symm.toLinearMap * (ρ g : Mat k 5) *
        Matrix.toLinAlgEquiv'.symm e.toLinearMap) = _
    simp only [map_mul, AlgEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro v
    change e (e.symm (matrixAction ρ g (e v))) = matrixAction ρ g (e v)
    exact e.apply_symm_apply _
  exact DFunLike.congr_fun h x

#eval "CHECKPOINT before 2238: matrix_column_apply"

/-- Reading a column using a coordinate vector. -/
theorem matrix_column_apply (M : Mat k 5) (i j : Fin 5) :
    (Matrix.toLinAlgEquiv' M) (Pi.single j (1 : k) : Fin 5 → k) i = M i j := by
  change (Matrix.toLin' M) (Pi.single j (1 : k) : Fin 5 → k) i = M i j
  rw [Matrix.toLin'_apply, Matrix.mulVec_single]
  simp [Matrix.col]

end ChangeBasis

section BlockCoordinates
variable {k V U : Type*} [Field k] [CharP k 2]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]

#eval "CHECKPOINT before 2253: adapted_last"

set_option maxHeartbeats 0 in
/-- A rank-one square-zero map reads off the last coordinate. -/
theorem adapted_last {D : Module.End k V} (A : HomologyModel D U)
    (hs : D * D = 0) (b : (Fin 3 → k) ≃ₗ[k] U) (y : V)
    (e : (Fin 5 → k) ≃ₗ[k] V) (he : ∀ x, e x = adaptedMap A b y x)
    (x : Fin 5 → k) : D (e x) = x 4 • D y := by
  rw [he]
  change D (x 0 • D y + A.incl (b (middleCoord k x)) + x 4 • y) = _
  rw [map_add, map_add, map_smul, A.D_incl,
    show D (D y) = 0 from DFunLike.congr_fun hs y, smul_zero,
    zero_add, map_smul, zero_add]

#eval "CHECKPOINT before 2263: adapted_first"

theorem adapted_first {D : Module.End k V} (A : HomologyModel D U)
    (b : (Fin 3 → k) ≃ₗ[k] U) (y : V)
    (e : (Fin 5 → k) ≃ₗ[k] V) (he : ∀ x, e x = adaptedMap A b y x) :
    e (Pi.single (0 : Fin 5) (1 : k) : Fin 5 → k) = D y := by
  have hm : middleCoord k (Pi.single (0 : Fin 5) (1 : k) : Fin 5 → k) = 0 := by
    funext i
    fin_cases i <;> simp [middleCoord, Pi.single_apply]
  rw [he]
  change (Pi.single (0 : Fin 5) (1 : k) : Fin 5 → k) 0 • D y +
    A.incl (b (middleCoord k (Pi.single (0 : Fin 5) (1 : k) : Fin 5 → k))) +
    (Pi.single (0 : Fin 5) (1 : k) : Fin 5 → k) 4 • y = _
  simp [hm, Pi.single_apply]

#eval "CHECKPOINT before 2278: adapted_block_shape"

set_option maxHeartbeats 0 in
/-- Fixed boundaries and trivial homology force the 1+3+1 block shape. -/
theorem adapted_block_shape {D : Module.End k V} (A : HomologyModel D U)
    (hs : D * D = 0) (hr : Module.finrank k D.range = 1)
    (b : (Fin 3 → k) ≃ₗ[k] U) (y : V) (hy : D y ≠ 0)
    (e : (Fin 5 → k) ≃ₗ[k] V) (he : ∀ x, e x = adaptedMap A b y x)
    (T : Module.End k V) (hc : Commute T D) (hf : T (D y) = D y)
    (ht : A.reduce T = 1) (M : Mat k 5)
    (hM : ∀ x, e ((Matrix.toLinAlgEquiv' M) x) = T (e x)) :
    M = block5 (fun i => M 0 ⟨i.val + 1, by omega⟩)
      (fun i => M ⟨i.val + 1, by omega⟩ 4) (M 0 4) := by
  let S := (Matrix.toLinAlgEquiv' M : Module.End k (Fin 5 → k))
  have hD (x : Fin 5 → k) := adapted_last A hs b y e he x
  have h0 := adapted_first A b y e he
  have hfirst : S (Pi.single (0 : Fin 5) (1 : k) : Fin 5 → k) = (Pi.single (0 : Fin 5) (1 : k) : Fin 5 → k) := by
    apply e.injective
    rw [hM, h0, hf]
  have hlast (x : Fin 5 → k) : (S x) 4 = x 4 := by
    have h : (S x) 4 • D y = x 4 • D y := by
      calc
        _ = D (e (S x)) := (hD (S x)).symm
        _ = D (T (e x)) := congrArg D (hM x)
        _ = T (D (e x)) := (DFunLike.congr_fun hc.eq (e x)).symm
        _ = x 4 • D y := by rw [hD, map_smul, hf]
    have hz : ((S x) 4 - x 4) • D y = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hy)
  have hmiddle (j : Fin 5) (hj : j ≠ 4) (i : Fin 5) (hi : i ≠ 0) :
      M i j = (Pi.single j (1 : k) : Fin 5 → k) i := by
    let x : Fin 5 → k := Pi.single j (1 : k)
    have hx : D (e x) = 0 := by rw [hD]; simp [x, Pi.single_apply, hj, Ne.symm hj]
    have hm := A.difference_mem_range_of_reduce_one T hc ht (e x) hx
    obtain ⟨c, hce⟩ := rank_one_range_eq_smul D hr y hy _ hm
    have hvec : S x = x + c • (Pi.single (0 : Fin 5) (1 : k) : Fin 5 → k) := by
      apply e.injective
      rw [hM, map_add, map_smul, h0]
      calc
        T (e x) = (T (e x) - e x) + e x := by abel
        _ = _ := by rw [hce, add_comm]
    have hh := congrFun hvec i
    change (Matrix.toLinAlgEquiv' M) (Pi.single j (1 : k) : Fin 5 → k) i = _ at hh
    rw [matrix_column_apply M i j] at hh
    simpa [x, Pi.single_apply, hi, Ne.symm hi] using hh
  have hc0 (i : Fin 5) : M i 0 = (Pi.single (0 : Fin 5) (1 : k) : Fin 5 → k) i := by
    exact (matrix_column_apply M i 0).symm.trans (congrFun hfirst i)
  have hr4 (j : Fin 5) : M 4 j = (Pi.single j (1 : k) : Fin 5 → k) 4 := by
    exact (matrix_column_apply M 4 j).symm.trans (hlast (Pi.single j (1 : k) : Fin 5 → k))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block5, hc0, hr4, hmiddle, Pi.single_apply]

#eval "CHECKPOINT before 2328: adapted_involution_shape"

set_option maxHeartbeats 0 in
/-- In the same basis the chosen involution is I + E_15. -/
theorem adapted_involution_shape {D : Module.End k V} (A : HomologyModel D U)
    (hs : D * D = 0) (b : (Fin 3 → k) ≃ₗ[k] U) (y : V)
    (e : (Fin 5 → k) ≃ₗ[k] V) (he : ∀ x, e x = adaptedMap A b y x)
    (M : Mat k 5)
    (hM : ∀ x, e ((Matrix.toLinAlgEquiv' M) x) = (1 + D) (e x)) :
    M = block5 0 0 1 := by
  have h0 := adapted_first A b y e he
  have hv (x : Fin 5 → k) : (Matrix.toLinAlgEquiv' M) x =
      x + x 4 • (Pi.single (0 : Fin 5) (1 : k) : Fin 5 → k) := by
    apply e.injective
    rw [hM, map_add, map_smul, h0]
    change e x + D (e x) = _
    rw [adapted_last A hs b y e he x]
  have hentry (i j : Fin 5) : M i j =
      (Pi.single j (1 : k) : Fin 5 → k) i + (Pi.single j (1 : k) : Fin 5 → k) 4 *
        (Pi.single (0 : Fin 5) (1 : k) : Fin 5 → k) i := by
    have hh := congrFun (hv (Pi.single j (1 : k) : Fin 5 → k)) i
    exact (matrix_column_apply M i j).symm.trans hh
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hentry, block5, Pi.single_apply]

end BlockCoordinates

section Transport
variable {k G : Type*} [Field k] [CharP k 2] [Group G]

#eval "CHECKPOINT before 2355: coordinateProjector"

/-- Change basis on endomorphism projectors by the same conjugation. -/
def coordinateProjector (u : (Mat k 5)ˣ) (F : EndMat k 5) : EndMat k 5 :=
  (↑((adjUnit u)⁻¹) : EndMat k 5) * F * (↑(adjUnit u) : EndMat k 5)

#eval "CHECKPOINT before 2358: coordinateProjector_apply"

theorem coordinateProjector_apply (u : (Mat k 5)ˣ) (F : EndMat k 5) (X : Mat k 5) :
    coordinateProjector u F X = (↑u⁻¹ : Mat k 5) * F (↑u * X * ↑u⁻¹) * ↑u := rfl

#eval "CHECKPOINT before 2361: coordinateRep_indecomp"

theorem coordinateRep_indecomp (ρ : Rep k G 5) (u : (Mat k 5)ˣ)
    (hi : Indecomp ρ) : Indecomp (coordinateRep ρ u) := by
  intro E hE hc
  let Y : Mat k 5 := ↑u * E * ↑u⁻¹
  have hy : Y * Y = Y := by
    calc
      _ = (↑u : Mat k 5) * (E * E) * ↑u⁻¹ := by simp [Y, mul_assoc]
      _ = Y := by rw [hE]
  have hY (g : G) : Y * (ρ g : Mat k 5) = (ρ g : Mat k 5) * Y := by
    have hh := congrArg (fun X : Mat k 5 => (↑u : Mat k 5) * X * ↑u⁻¹) (hc g)
    change (↑u : Mat k 5) * (E * ↑(u⁻¹ * ρ g * u)) * ↑u⁻¹ =
      ↑u * (↑(u⁻¹ * ρ g * u) * E) * ↑u⁻¹ at hh
    simpa [Y, mul_assoc] using hh
  rcases hi Y hy hY with h | h
  · left
    have hh := congrArg (fun X : Mat k 5 => (↑u⁻¹ : Mat k 5) * X * ↑u) h
    simpa [Y, mul_assoc] using hh
  · right
    have hh := congrArg (fun X : Mat k 5 => (↑u⁻¹ : Mat k 5) * X * ↑u) h
    simpa [Y, mul_assoc] using hh

#eval "CHECKPOINT before 2383: coordinateProjector_properties"

set_option maxHeartbeats 0 in
theorem coordinateProjector_properties (ρ : Rep k G 5) (u : (Mat k 5)ˣ)
    (F : EndMat k 5) (hF : TraceProjector F) (hEq : Equivariant ρ F) :
    TraceProjector (coordinateProjector u F) ∧
      Equivariant (coordinateRep ρ u) (coordinateProjector u F) ∧
      linRank F % 2 = linRank (coordinateProjector u F) % 2 := by
  let P := coordinateProjector u F
  have hp (X : Mat k 5) : P X = (↑u⁻¹ : Mat k 5) * F (↑u * X * ↑u⁻¹) * ↑u :=
    coordinateProjector_apply u F X
  have hP : TraceProjector P := by
    constructor
    · intro X
      simp only [hp]
      simp [mul_assoc, hF.idem]
    · rw [hp]
      simp [hF.kills_one]
    · intro X
      rw [hp]
      calc
        _ = Matrix.trace ((↑u : Mat k 5) *
            ((↑(u⁻¹) : Mat k 5) * F (↑u * X * ↑u⁻¹))) :=
          Matrix.trace_mul_comm _ _
        _ = Matrix.trace (F (↑u * X * ↑u⁻¹)) := by
          simp [← mul_assoc]
        _ = 0 := hF.trace_zero _
  have hconj (g : G) (X : Mat k 5) :
      conj (coordinateRep ρ u) g X =
        (↑u⁻¹ : Mat k 5) * conj ρ g (↑u * X * ↑u⁻¹) * ↑u := by
    change (↑(u⁻¹ * ρ g * u) : Mat k 5) * X *
      ↑((u⁻¹ * ρ g * u)⁻¹) = _
    simp [conj, mul_assoc]
  have heq : Equivariant (coordinateRep ρ u) P := by
    intro g X
    calc
      _ = (↑u⁻¹ : Mat k 5) * F (conj ρ g (↑u * X * ↑u⁻¹)) * ↑u := by
        rw [hp, hconj]
        simp [mul_assoc]
      _ = (↑u⁻¹ : Mat k 5) * conj ρ g (F (↑u * X * ↑u⁻¹)) * ↑u := by
        rw [hEq]
      _ = _ := by
        rw [hconj, hp]
        simp [mul_assoc]
  have ht : LinearMap.trace k (Mat k 5) P = LinearMap.trace k (Mat k 5) F := by
    change LinearMap.trace k (Mat k 5)
      ((↑((adjUnit u)⁻¹) : EndMat k 5) * F * (↑(adjUnit u) : EndMat k 5)) = _
    simpa only [inv_inv] using (LinearMap.trace_conj k F (adjUnit u)⁻¹)
  have htf : LinearMap.trace k (Mat k 5) F = (linRank F : k) := by
    have h : IsIdempotentElem F := LinearMap.ext hF.idem
    exact h.isProj_range.trace
  have htp : LinearMap.trace k (Mat k 5) P = (linRank P : k) := by
    have h : IsIdempotentElem P := LinearMap.ext hP.idem
    exact h.isProj_range.trace
  have hiff : linRank F % 2 = 0 ↔ linRank P % 2 = 0 := by
    constructor
    · intro h
      apply projection_rank_even_of_trace_zero P hP.idem
      rw [ht, htf]
      exact (CharP.cast_eq_zero_iff k 2 _).mpr (Nat.dvd_iff_mod_eq_zero.mpr h)
    · intro h
      apply projection_rank_even_of_trace_zero F hF.idem
      rw [← ht, htp]
      exact (CharP.cast_eq_zero_iff k 2 _).mpr (Nat.dvd_iff_mod_eq_zero.mpr h)
  refine ⟨hP, heq, ?_⟩
  change linRank F % 2 = linRank P % 2
  omega

end Transport

end
end WeakBensonDim5


namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module

#eval "CHECKPOINT before 2460: central_reduction"

set_option maxHeartbeats 0 in
/-- The first of the three outstanding reductions in the original draft. -/
theorem central_reduction {k G : Type*} [Field k] [CharP k 2]
    [Group G] [Fintype G]
    (ρ : Rep k G 5) (hG : IsTwoGroup G) (hρ : Indecomp ρ)
    (F : EndMat k 5) (hF : TraceProjector F) (hEq : Equivariant ρ F) :
    linRank F % 2 = 0 ∨
    ∃ (σ : Rep k G 5) (_B : BlockData σ) (P : EndMat k 5),
      Indecomp σ ∧ NoRankTwo σ ∧ TraceProjector P ∧ Equivariant σ P ∧
      linRank F % 2 = linRank P % 2 := by
  by_cases hOdd : linRank F % 2 = 0
  · exact Or.inl hOdd
  right
  obtain ⟨z, hz, hr, hc, H, A, hd, ht⟩ :=
    central_reduction_homology ρ hG hρ F hF hEq hOdd
  have hs := matrixDiff_square_zero ρ z hz
  have hr' : Module.finrank k (matrixDiff ρ z).range = 1 :=
    (matrix_rank_bridge ((ρ z : Mat k 5) - 1)).trans hr
  have hv : Module.finrank k (Fin 5 → k) = 5 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  obtain ⟨y, b, e, hy, he⟩ := exists_adapted_coordinates A hs hr' hv hd
  let u := coordinateUnit e
  let σ := coordinateRep ρ u
  let P := coordinateProjector u F
  have hcomm (g : G) : Commute (matrixAction ρ g) (matrixDiff ρ z) :=
    matrixAction_commute_diff ρ z g (hc g)
  have hfixed (g : G) : matrixAction ρ g (matrixDiff ρ z y) = matrixDiff ρ z y :=
    rank_one_range_fixed (matrixDiff ρ z) hr' (matrixAction ρ)
      (isPGroup_of_twoGroup hG) hcomm g y
  have hint (g : G) (x : Fin 5 → k) :
      e ((Matrix.toLinAlgEquiv' (σ g : Mat k 5)) x) = matrixAction ρ g (e x) :=
    coordinateAction_intertwines ρ e g x
  have hform (g : G) : (σ g : Mat k 5) =
      block5 (fun i => (σ g : Mat k 5) 0 ⟨i.val + 1, by omega⟩)
        (fun i => (σ g : Mat k 5) ⟨i.val + 1, by omega⟩ 4) ((σ g : Mat k 5) 0 4) :=
    adapted_block_shape A hs hr' b y hy e he (matrixAction ρ g)
      (hcomm g) (hfixed g) (ht g) (σ g : Mat k 5) (hint g)
  have hzact : matrixAction ρ z = 1 + matrixDiff ρ z := by
    rw [matrixAction_sub_one]
    abel
  have hzform : (σ z : Mat k 5) = block5 0 0 1 := by
    apply adapted_involution_shape A hs b y e he
    intro x
    rw [hint, hzact]
  let B : BlockData σ := {
    z := z
    a := fun g i => (σ g : Mat k 5) 0 ⟨i.val + 1, by omega⟩
    b := fun g i => (σ g : Mat k 5) ⟨i.val + 1, by omega⟩ 4
    c := fun g => (σ g : Mat k 5) 0 4
    form := hform
    z_form := hzform }
  obtain ⟨hP, hPEq, hParity⟩ := coordinateProjector_properties ρ u F hF hEq
  have hNo : NoRankTwo σ := noRankTwo_of_odd_projector σ P hP hPEq
    (fun h => hOdd (hParity.trans h))
  exact ⟨σ, B, P, coordinateRep_indecomp ρ u hρ, hNo, hP, hPEq, hParity⟩

end
end WeakBensonDim5


/-! Round 6: elementary block algebra for subgroup selection. -/
namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module
open scoped BigOperators

section SelectionBlockAlgebra
variable {k G : Type*} [Field k] [CharP k 2] [Group G]

#eval "CHECKPOINT before 2528: block5_mul"

/-- Multiplication law for the 1+3+1 block matrices. -/
theorem block5_mul (a b a' b' : Fin 3 → k) (c c' : k) :
    block5 a b c * block5 a' b' c' =
      block5 (a + a') (b + b') (c + c' + pair a b') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block5, pair, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

 theorem block5_zero : block5 (0 : Fin 3 → k) 0 (0 : k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block5, Matrix.one_apply]

 theorem block5_sq (a b : Fin 3 → k) (c : k) :
    block5 a b c * block5 a b c = block5 0 0 (pair a b) := by
  rw [block5_mul]
  have ha : a + a = 0 := by
    funext i
    exact CharTwo.add_self_eq_zero _
  have hb : b + b = 0 := by
    funext i
    exact CharTwo.add_self_eq_zero _
  rw [ha, hb, CharTwo.add_self_eq_zero, zero_add]

 theorem block5_a_entry (a b : Fin 3 → k) (c : k) (j : Fin 3) :
    block5 a b c 0 ⟨j.val + 1, by omega⟩ = a j := by
  fin_cases j <;> rfl

 theorem block5_b_entry (a b : Fin 3 → k) (c : k) (i : Fin 3) :
    block5 a b c ⟨i.val + 1, by omega⟩ 4 = b i := by
  fin_cases i <;> rfl

 theorem block_a_mul {ρ : Rep k G 5} (B : BlockData ρ) (g h : G) :
    B.a (g*h) = B.a g + B.a h := by
  have he : block5 (B.a (g*h)) (B.b (g*h)) (B.c (g*h)) =
      block5 (B.a g + B.a h) (B.b g + B.b h)
        (B.c g + B.c h + pair (B.a g) (B.b h)) := by
    rw [← B.form (g*h), map_mul, Units.val_mul, B.form g, B.form h, block5_mul]
  funext j
  have hj := congrArg (fun M : Mat k 5 => M 0 ⟨j.val + 1, by omega⟩) he
  simpa only [block5_a_entry] using hj

 theorem block_b_mul {ρ : Rep k G 5} (B : BlockData ρ) (g h : G) :
    B.b (g*h) = B.b g + B.b h := by
  have he : block5 (B.a (g*h)) (B.b (g*h)) (B.c (g*h)) =
      block5 (B.a g + B.a h) (B.b g + B.b h)
        (B.c g + B.c h + pair (B.a g) (B.b h)) := by
    rw [← B.form (g*h), map_mul, Units.val_mul, B.form g, B.form h, block5_mul]
  funext i
  have hi := congrArg (fun M : Mat k 5 => M ⟨i.val + 1, by omega⟩ 4) he
  simpa only [block5_b_entry] using hi

 theorem block_square_iff {ρ : Rep k G 5} (B : BlockData ρ) (g : G) :
    (ρ g)^2 = 1 ↔ pair (B.a g) (B.b g) = 0 := by
  constructor
  · intro h
    have he : (ρ g : Mat k 5) * (ρ g : Mat k 5) = 1 := by
      simpa only [sq, Units.val_mul, Units.val_one] using congrArg Units.val h
    rw [B.form g, block5_sq] at he
    have hh := congrArg (fun M : Mat k 5 => M 0 4) he
    simpa [block5, Matrix.one_apply] using hh
  · intro h
    apply Units.ext
    rw [sq, Units.val_mul, Units.val_one, B.form g, block5_sq, h, block5_zero]

#eval "CHECKPOINT before 2594: block_diff_rank_ne_one"

set_option maxHeartbeats 0 in
/-- If both off-diagonal middle blocks are nonzero, the difference has
rank at least two. This proof uses only two columns and the rank-one lemma. -/
theorem block_diff_rank_ne_one (a b : Fin 3 → k) (c : k)
    (ha : a ≠ 0) (hb : b ≠ 0) : (block5 a b c - 1).rank ≠ 1 := by
  intro hr
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, a j ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, b i ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  let D := (Matrix.toLinAlgEquiv' (block5 a b c - 1) : Module.End k (Fin 5 → k))
  let J : Fin 5 := ⟨j.val + 1, by omega⟩
  let I : Fin 5 := ⟨i.val + 1, by omega⟩
  let x : Fin 5 → k := Pi.single J (1 : k)
  let y : Fin 5 → k := Pi.single (4 : Fin 5) (1 : k)
  have hx0 : D x 0 = a j := by
    change (Matrix.toLinAlgEquiv' (block5 a b c - 1)) (Pi.single J (1 : k) : Fin 5 → k) 0 = _
    rw [matrix_column_apply]
    fin_cases j <;> simp [J, block5, Matrix.one_apply]
  have hxI : D x I = 0 := by
    change (Matrix.toLinAlgEquiv' (block5 a b c - 1)) (Pi.single J (1 : k) : Fin 5 → k) I = _
    rw [matrix_column_apply]
    fin_cases i <;> fin_cases j <;> simp [I, J, block5, Matrix.one_apply]
  have hyI : D y I = b i := by
    change (Matrix.toLinAlgEquiv' (block5 a b c - 1)) (Pi.single (4 : Fin 5) (1 : k) : Fin 5 → k) I = _
    rw [matrix_column_apply]
    fin_cases i <;> simp [I, block5, Matrix.one_apply]
  have hx : D x ≠ 0 := by
    intro h
    exact hj (by simpa [h] using hx0.symm)
  have hd : Module.finrank k D.range = 1 :=
    (matrix_rank_bridge (block5 a b c - 1)).trans hr
  obtain ⟨t,ht⟩ := rank_one_range_eq_smul D hd x hx (D y) ⟨y,rfl⟩
  have he := congrFun ht I
  change D y I = t * D x I at he
  rw [hyI,hxI,mul_zero] at he
  exact hi he

 theorem block_noRankTwo_pair {ρ : Rep k G 5} (B : BlockData ρ)
    (hNo : NoRankTwo ρ) (g : G) (ha : B.a g ≠ 0) (hb : B.b g ≠ 0) :
    pair (B.a g) (B.b g) ≠ 0 := by
  intro hpair
  have hs := (block_square_iff B g).2 hpair
  have hn : ρ g ≠ 1 := by
    intro he
    have hm : block5 (B.a g) (B.b g) (B.c g) = 1 := by
      rw [← B.form g, he, Units.val_one]
    apply ha
    funext j
    have hj := congrArg (fun M : Mat k 5 => M 0 ⟨j.val + 1, by omega⟩) hm
    fin_cases j <;> simpa [block5, Matrix.one_apply] using hj
  rcases rank_one_or_two (ρ g) hn hs with hr | hr
  · rw [B.form g] at hr
    exact block_diff_rank_ne_one _ _ _ ha hb hr
  · exact hNo g hs hr

#eval "CHECKPOINT before 2650: middleOuter"

/-- A rank-one projection on the three middle coordinates. -/
def middleOuter (u v : Fin 3 → k) : Mat k 5 :=
  !![0, 0, 0, 0, 0;
     0, u 0*v 0, u 0*v 1, u 0*v 2, 0;
     0, u 1*v 0, u 1*v 1, u 1*v 2, 0;
     0, u 2*v 0, u 2*v 1, u 2*v 2, 0;
     0, 0, 0, 0, 0]

set_option maxHeartbeats 0 in
 theorem middleOuter_idem (u v : Fin 3 → k) (h : pair v u = 1) :
    middleOuter u v * middleOuter u v = middleOuter u v := by
  simp [pair, Fin.sum_univ_succ] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [middleOuter, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first | (ring; done) | linear_combination (u 0*v 0)*h | linear_combination (u 0*v 1)*h |
      linear_combination (u 0*v 2)*h | linear_combination (u 1*v 0)*h |
      linear_combination (u 1*v 1)*h | linear_combination (u 1*v 2)*h |
      linear_combination (u 2*v 0)*h | linear_combination (u 2*v 1)*h |
      linear_combination (u 2*v 2)*h

set_option maxHeartbeats 0 in
 theorem block_mul_middleOuter (a b u v : Fin 3 → k) (c : k)
    (h : pair a u = 0) : block5 a b c * middleOuter u v = middleOuter u v := by
  simp [pair, Fin.sum_univ_succ] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [middleOuter, block5, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first | (ring; done) | linear_combination (v 0)*h | linear_combination (v 1)*h |
      linear_combination (v 2)*h

set_option maxHeartbeats 0 in
 theorem middleOuter_mul_block (a b u v : Fin 3 → k) (c : k)
    (h : pair v b = 0) : middleOuter u v * block5 a b c = middleOuter u v := by
  simp [pair, Fin.sum_univ_succ] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [middleOuter, block5, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    first | (ring; done) | linear_combination (u 0)*h | linear_combination (u 1)*h |
      linear_combination (u 2)*h

#eval "CHECKPOINT before 2692: block_indecomp_no_middle_split"

/-- A common fixed middle vector separated from the span of the b's
would give a nontrivial direct summand, contradicting indecomposability. -/
theorem block_indecomp_no_middle_split {ρ : Rep k G 5} (B : BlockData ρ)
    (hρ : Indecomp ρ) (u v : Fin 3 → k) (huv : pair v u = 1)
    (ha : ∀ g, pair (B.a g) u = 0) (hb : ∀ g, pair v (B.b g) = 0) : False := by
  let E := middleOuter u v
  have hE : E * E = E := middleOuter_idem u v huv
  have hc (g : G) : E * (ρ g : Mat k 5) = (ρ g : Mat k 5) * E := by
    change middleOuter u v * (ρ g : Mat k 5) = (ρ g : Mat k 5) * middleOuter u v
    rw [B.form, middleOuter_mul_block _ _ _ _ _ (hb g), block_mul_middleOuter _ _ _ _ _ (ha g)]
  rcases hρ E hE hc with h | h
  · have h0 : u 0 * v 0 = 0 := by
      simpa [E, middleOuter] using congrArg (fun M : Mat k 5 => M 1 1) h
    have h1 : u 1 * v 1 = 0 := by
      simpa [E, middleOuter] using congrArg (fun M : Mat k 5 => M 2 2) h
    have h2 : u 2 * v 2 = 0 := by
      simpa [E, middleOuter] using congrArg (fun M : Mat k 5 => M 3 3) h
    simp [pair, Fin.sum_univ_succ, mul_comm (v 0) (u 0), mul_comm (v 1) (u 1),
      mul_comm (v 2) (u 2), h0, h1, h2] at huv
  · have hh := congrArg (fun M : Mat k 5 => M 0 0) h
    have hz : (0 : k) = 1 := by simpa [E, middleOuter] using hh
    exact zero_ne_one hz

end SelectionBlockAlgebra
end
end WeakBensonDim5


-- Final audit: inspect these declarations for sorryAx.

/-! Round 7: explicit three-dimensional linear algebra and subgroup selection. -/
namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module
open scoped BigOperators

section SelectionGeometry
variable {k : Type*} [Field k]

abbrev Mid (k : Type*) := Fin 3 → k

#eval "CHECKPOINT before 2731: cross3"

def cross3 (a b : Mid k) : Mid k :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

#eval "CHECKPOINT before 2734: pair_symm"

theorem pair_symm (a b : Mid k) : pair a b = pair b a := by
  simp [pair, Fin.sum_univ_succ] <;> ring

#eval "CHECKPOINT before 2737: pair_add_left"

theorem pair_add_left (a b c : Mid k) : pair (a+b) c = pair a c + pair b c := by
  simp [pair, Fin.sum_univ_succ, Pi.add_apply] <;> ring

#eval "CHECKPOINT before 2740: pair_add_right"

theorem pair_add_right (a b c : Mid k) : pair a (b+c) = pair a b + pair a c := by
  simp [pair, Fin.sum_univ_succ, Pi.add_apply] <;> ring

#eval "CHECKPOINT before 2743: pair_sub_left"

theorem pair_sub_left (a b c : Mid k) : pair (a-b) c = pair a c - pair b c := by
  simp [pair, Fin.sum_univ_succ, Pi.sub_apply] <;> ring

#eval "CHECKPOINT before 2746: pair_smul_left"

theorem pair_smul_left (t : k) (a b : Mid k) : pair (t • a) b = t * pair a b := by
  simp [pair, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul] <;> ring

#eval "CHECKPOINT before 2749: pair_smul_right"

theorem pair_smul_right (t : k) (a b : Mid k) : pair a (t • b) = t * pair a b := by
  rw [pair_symm a, pair_smul_left, pair_symm b]

@[simp] theorem pair_zero_left (a : Mid k) : pair 0 a = 0 := by simp [pair]
@[simp] theorem pair_zero_right (a : Mid k) : pair a 0 = 0 := by simp [pair]

#eval "CHECKPOINT before 2755: cross3_orth_left"

theorem cross3_orth_left (a b : Mid k) : pair a (cross3 a b) = 0 := by
  simp [pair, cross3, Fin.sum_univ_succ] <;> ring

#eval "CHECKPOINT before 2758: cross3_orth_right"

theorem cross3_orth_right (a b : Mid k) : pair b (cross3 a b) = 0 := by
  simp [pair, cross3, Fin.sum_univ_succ] <;> ring

#eval "CHECKPOINT before 2761: cross3_cross_pair"

theorem cross3_cross_pair (a b c d : Mid k) :
    pair (cross3 a b) (cross3 c d) = pair a c * pair b d - pair a d * pair b c := by
  simp [pair, cross3, Fin.sum_univ_succ] <;> ring

#eval "CHECKPOINT before 2765: cross3_triple"

theorem cross3_triple (a b w : Mid k) :
    cross3 (cross3 a b) w = pair a w • b - pair b w • a := by
  funext i
  fin_cases i <;> simp [cross3, pair, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul] <;> ring

#eval "CHECKPOINT before 2770: cross3_smul_zero"

theorem cross3_smul_zero (a : Mid k) (t : k) : cross3 a (t • a) = 0 := by
  funext i
  fin_cases i <;> simp [cross3, Pi.smul_apply, smul_eq_mul] <;> ring

#eval "CHECKPOINT before 2775: cross3_eq_zero_iff_smul"

set_option maxHeartbeats 0 in
theorem cross3_eq_zero_iff_smul (a b : Mid k) (ha : a ≠ 0) :
    cross3 a b = 0 ↔ ∃ t : k, b = t • a := by
  constructor
  · intro hc
    obtain ⟨i,hi⟩ : ∃ i : Fin 3, a i ≠ 0 := by
      by_contra! h
      exact ha (funext h)
    have h0 : a 1*b 2 - a 2*b 1 = 0 := by simpa [cross3] using congrFun hc 0
    have h1 : a 2*b 0 - a 0*b 2 = 0 := by simpa [cross3] using congrFun hc 1
    have h2 : a 0*b 1 - a 1*b 0 = 0 := by simpa [cross3] using congrFun hc 2
    have hm (j l : Fin 3) : a j * b l = a l * b j := by
      have e0 := sub_eq_zero.mp h0
      have e1 := sub_eq_zero.mp h1
      have e2 := sub_eq_zero.mp h2
      fin_cases j <;> fin_cases l <;>
        first | rfl | exact e0 | exact e0.symm | exact e1 | exact e1.symm |
          exact e2 | exact e2.symm
    refine ⟨b i / a i, ?_⟩
    funext j
    change b j = (b i / a i) * a j
    field_simp [hi] <;> first | linear_combination (hm i j) | linear_combination -(hm i j)
  · rintro ⟨t,rfl⟩
    exact cross3_smul_zero a t

#eval "CHECKPOINT before 2800: exists_pair_one"

/-- A nonzero vector admits a dot-product functional taking value one. -/
theorem exists_pair_one (a : Mid k) (ha : a ≠ 0) : ∃ v : Mid k, pair v a = 1 := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, a i ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  let v : Mid k := Pi.single i (a i)⁻¹
  refine ⟨v, ?_⟩
  fin_cases i <;> simp [v, pair, Fin.sum_univ_succ, Pi.single_apply] <;>
    exact inv_mul_cancel₀ hi

#eval "CHECKPOINT before 2809: exists_cross3_nonzero"

theorem exists_cross3_nonzero (a : Mid k) (ha : a ≠ 0) : ∃ b : Mid k, cross3 a b ≠ 0 := by
  by_contra! h
  have h0 : cross3 a ![0,1,0] = 0 := h _
  have h1 : cross3 a ![1,0,0] = 0 := h _
  have e0 : a 0 = 0 := by simpa [cross3] using congrFun h0 2
  have e1 : a 1 = 0 := by simpa [cross3] using congrFun h1 2
  have e2 : a 2 = 0 := by simpa [cross3] using congrFun h1 1
  apply ha
  funext i
  fin_cases i <;> simp [e0,e1,e2]

#eval "CHECKPOINT before 2821: cross3_detect"

/-- Two independent rows have a common kernel equal to the cross-product line. -/
theorem cross3_detect (a b u v : Mid k) (hu : cross3 a b = u) (hn : u ≠ 0)
    (hv : pair v u = 1) (w : Mid k) (ha : pair a w = 0) (hb : pair b w = 0)
    (hw : pair v w = 0) : w = 0 := by
  have hz : cross3 u w = 0 := by rw [← hu, cross3_triple, ha,hb,zero_smul,zero_smul,sub_zero]
  obtain ⟨t, rfl⟩ := (cross3_eq_zero_iff_smul u w hn).1 hz
  rw [pair_smul_right, hv, mul_one] at hw
  rw [hw, zero_smul]

#eval "CHECKPOINT before 2830: separator_adjust"

/-- A functional separating u from b, preserving orthogonality to b. -/
theorem separator_adjust (a b u : Mid k) (hu : u ≠ 0) (hau : pair a u = 0)
    (hab : b = 0 ∨ pair a b ≠ 0) :
    ∃ v : Mid k, pair v u = 1 ∧ pair v b = 0 := by
  obtain ⟨v,hv⟩ := exists_pair_one u hu
  rcases hab with rfl | hab
  · exact ⟨v,hv,pair_zero_right _⟩
  let t := pair v b / pair a b
  refine ⟨v - t • a, ?_, ?_⟩
  · rw [pair_sub_left,pair_smul_left,hau,mul_zero,sub_zero,hv]
  · rw [pair_sub_left,pair_smul_left]
    dsimp [t]
    rw [div_mul_cancel₀ _ hab, sub_self]

end SelectionGeometry

section FourSplitConstruction
variable {k G : Type*} [Field k] [CharP k 2] [Group G]

#eval "CHECKPOINT before 2848: midIndex"

def midIndex (i : Fin 3) : Fin 5 := ⟨i.val + 1, by omega⟩

#eval "CHECKPOINT before 2850: midEmbed"

def midEmbed (u : Mid k) : Fin 5 → k := ![0,u 0,u 1,u 2,0]

#eval "CHECKPOINT before 2852: middleOuter_action"

theorem middleOuter_action (u v : Mid k) (x : Fin 5 → k) :
    (Matrix.toLinAlgEquiv' (middleOuter u v)) x = pair v (middleCoord k x) • midEmbed u := by
  change (Matrix.toLin' (middleOuter u v)) x = _
  rw [Matrix.toLin'_apply]
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct,
    middleOuter, middleCoord, midEmbed, pair, Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul] <;> ring

#eval "CHECKPOINT before 2861: middleOuter_complement_rank"

set_option maxHeartbeats 0 in
theorem middleOuter_complement_rank (u v : Mid k) (hv : pair v u = 1) :
    (1 - middleOuter u v).rank = 4 := by
  let P := (Matrix.toLinAlgEquiv' (middleOuter u v) : Module.End k (Fin 5 → k))
  let L : k →ₗ[k] (Fin 5 → k) := {
    toFun := fun t => t • midEmbed u
    map_add' := fun a b => add_smul a b _
    map_smul' := by intro a b; simp [smul_smul] }
  have hm : midEmbed u ≠ 0 := by
    intro h
    have hu : u = 0 := by
      funext i
      have he := congrFun h (midIndex i)
      fin_cases i <;> simpa [midEmbed,midIndex] using he
    rw [hu,pair_zero_right] at hv
    exact zero_ne_one hv
  have hi : Function.Injective L := by
    intro a b hab
    have hh : (a-b) • midEmbed u = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr hab
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hm)
  have hr : P.range = L.range := by
    ext x
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨pair v (middleCoord k w),(middleOuter_action u v w).symm⟩
    · rintro ⟨t,rfl⟩
      refine ⟨t • midEmbed u, ?_⟩
      change (Matrix.toLinAlgEquiv' (middleOuter u v)) (t • midEmbed u) = t • midEmbed u
      have he : middleCoord k (midEmbed u) = u := by
        funext i
        fin_cases i <;> rfl
      rw [middleOuter_action,map_smul,he,pair_smul_right,hv,mul_one]
  have hdim : Module.finrank k P.range = 1 := by
    have hk : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
    have hl := L.finrank_range_add_finrank_ker
    rw [hk, finrank_bot, add_zero, Module.finrank_self] at hl
    rw [hr]
    exact hl
  have hp : IsIdempotentElem P := by
    change P * P = P
    change Matrix.toLinAlgEquiv' (middleOuter u v) * Matrix.toLinAlgEquiv' (middleOuter u v) = _
    rw [← map_mul,middleOuter_idem u v hv]
  have hd := P.finrank_range_add_finrank_ker
  rw [LinearMap.IsIdempotentElem.ker_eq_range_one_sub hp,hdim,Module.finrank_pi,Fintype.card_fin] at hd
  rw [← matrix_rank_bridge]
  rw [map_sub,map_one]
  change Module.finrank k (1-P).range = 4
  omega

#eval "CHECKPOINT before 2912: commute_z_entries"

set_option maxHeartbeats 0 in
theorem commute_z_entries (Q : Mat k 5)
    (hc : Q * block5 0 0 1 = block5 0 0 1 * Q) :
    (∀ i : Fin 5, i ≠ 0 → Q i 0 = 0) ∧
    (∀ j : Fin 5, j ≠ 4 → Q 4 j = 0) ∧ Q 0 0 = Q 4 4 := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have he := congrArg (fun M : Mat k 5 => M i 4) hc
    fin_cases i <;> simp_all [block5,Matrix.mul_apply,Fin.sum_univ_succ] <;>
      first | linear_combination he | linear_combination -he
  · intro j hj
    have he := congrArg (fun M : Mat k 5 => M 0 j) hc
    fin_cases j <;> simp_all [block5,Matrix.mul_apply,Fin.sum_univ_succ] <;>
      first | linear_combination he | linear_combination -he
  · have he := congrArg (fun M : Mat k 5 => M 0 4) hc
    simp [block5,Matrix.mul_apply,Fin.sum_univ_succ] at he
    first | exact he | linear_combination he | linear_combination -he

#eval "CHECKPOINT before 2930: corner_mid_column"

set_option maxHeartbeats 0 in
theorem corner_mid_column (Q : Mat k 5) (a b : Mid k) (c : k)
    (h00 : Q 0 0 = 0) (hrow : ∀ j : Fin 5, Q 4 j = 0)
    (hc : Q * block5 a b c = block5 a b c * Q) (j : Fin 3) :
    pair a (fun i => Q (midIndex i) (midIndex j)) = 0 := by
  have he := congrArg (fun M : Mat k 5 => M 0 (midIndex j)) hc
  fin_cases j <;> simp [block5,pair,midIndex,Matrix.mul_apply,Fin.sum_univ_succ,h00,hrow] at he ⊢ <;>
    exact he

#eval "CHECKPOINT before 2939: corner_mid_row"

set_option maxHeartbeats 0 in
theorem corner_mid_row (Q : Mat k 5) (a b : Mid k) (c : k)
    (h44 : Q 4 4 = 0) (hcol : ∀ i : Fin 5, Q i 0 = 0)
    (hc : Q * block5 a b c = block5 a b c * Q) (i : Fin 3) :
    pair (fun j => Q (midIndex i) (midIndex j)) b = 0 := by
  have he := congrArg (fun M : Mat k 5 => M (midIndex i) 4) hc
  fin_cases i <;> simp [block5,pair,midIndex,Matrix.mul_apply,Fin.sum_univ_succ,h44,hcol] at he ⊢ <;>
    linear_combination he

#eval "CHECKPOINT before 2948: corner_outer_column"

set_option maxHeartbeats 0 in
theorem corner_outer_column (Q : Mat k 5) (u v : Mid k) (hu : u ≠ 0)
    (hc : middleOuter u v * Q = 0) (j : Fin 3) :
    pair v (fun i => Q (midIndex i) (midIndex j)) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  apply (mul_eq_zero.mp (show u i * pair v (fun l => Q (midIndex l) (midIndex j)) = 0 from ?_)).resolve_left hi
  have he := congrArg (fun M : Mat k 5 => M (midIndex i) (midIndex j)) hc
  have hentry : (middleOuter u v * Q) (midIndex i) (midIndex j) =
      u i * pair v (fun l => Q (midIndex l) (midIndex j)) := by
    fin_cases i <;> fin_cases j <;>
      simp [middleOuter,pair,midIndex,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
  change (middleOuter u v * Q) (midIndex i) (midIndex j) = 0 at he
  exact hentry.symm.trans he

#eval "CHECKPOINT before 2964: corner_outer_row"

set_option maxHeartbeats 0 in
theorem corner_outer_row (Q : Mat k 5) (u v : Mid k) (hv : v ≠ 0)
    (hc : Q * middleOuter u v = 0) (i : Fin 3) :
    pair (fun j => Q (midIndex i) (midIndex j)) u = 0 := by
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  apply (mul_eq_zero.mp (show pair (fun l => Q (midIndex i) (midIndex l)) u * v j = 0 from ?_)).resolve_right hj
  have he := congrArg (fun M : Mat k 5 => M (midIndex i) (midIndex j)) hc
  have hentry : (Q * middleOuter u v) (midIndex i) (midIndex j) =
      pair (fun l => Q (midIndex i) (midIndex l)) u * v j := by
    fin_cases i <;> fin_cases j <;>
      simp [middleOuter,pair,midIndex,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
  change (Q * middleOuter u v) (midIndex i) (midIndex j) = 0 at he
  exact hentry.symm.trans he

#eval "CHECKPOINT before 2980: MiddleDetect"

/-- Either the row or the column conditions can detect every middle vector. -/
def MiddleDetect (a a' b b' u v : Mid k) : Prop :=
  (∀ w : Mid k, pair a w = 0 → pair a' w = 0 → pair v w = 0 → w = 0) ∨
  (∀ w : Mid k, pair w b = 0 → pair w b' = 0 → pair w u = 0 → w = 0)

#eval "CHECKPOINT before 2985: corner_zero_of_first_zero"

set_option maxHeartbeats 0 in
theorem corner_zero_of_first_zero (Q : Mat k 5) (a a' b b' u v : Mid k) (c c' : k)
    (hv : pair v u = 1) (hdet : MiddleDetect a a' b b' u v)
    (hQ : Q*Q=Q) (h00 : Q 0 0 = 0)
    (hz : Q * block5 0 0 1 = block5 0 0 1 * Q)
    (hg : Q * block5 a b c = block5 a b c * Q)
    (hh : Q * block5 a' b' c' = block5 a' b' c' * Q)
    (hP : middleOuter u v * Q = 0) (hP' : Q * middleOuter u v = 0) : Q = 0 := by
  obtain ⟨hcol,hrow,hdiag⟩ := commute_z_entries Q hz
  have h44 : Q 4 4 = 0 := hdiag.symm.trans h00
  have hc0 (i : Fin 5) : Q i 0 = 0 := by
    by_cases hi : i = 0
    · simpa [hi] using h00
    · exact hcol i hi
  have hr0 (j : Fin 5) : Q 4 j = 0 := by
    by_cases hj : j = 4
    · simpa [hj] using h44
    · exact hrow j hj
  have hu : u ≠ 0 := by intro he; rw [he,pair_zero_right] at hv; exact zero_ne_one hv
  have hv' : v ≠ 0 := by intro he; rw [he,pair_zero_left] at hv; exact zero_ne_one hv
  have hm (i j : Fin 3) : Q (midIndex i) (midIndex j) = 0 := by
    rcases hdet with h | h
    · exact congrFun (h (fun l => Q (midIndex l) (midIndex j))
        (corner_mid_column Q a b c h00 hr0 hg j)
        (corner_mid_column Q a' b' c' h00 hr0 hh j)
        (corner_outer_column Q u v hu hP j)) i
    · exact congrFun (h (fun l => Q (midIndex i) (midIndex l))
        (corner_mid_row Q a b c h44 hc0 hg i)
        (corner_mid_row Q a' b' c' h44 hc0 hh i)
        (corner_outer_row Q u v hv' hP' i)) j
  have hmid : Q 1 1 = 0 ∧ Q 1 2 = 0 ∧ Q 1 3 = 0 ∧ Q 2 1 = 0 ∧ Q 2 2 = 0 ∧ Q 2 3 = 0 ∧ Q 3 1 = 0 ∧ Q 3 2 = 0 ∧ Q 3 3 = 0 := by
    exact ⟨hm 0 0,hm 0 1,hm 0 2,hm 1 0,hm 1 1,hm 1 2,hm 2 0,hm 2 1,hm 2 2⟩
  rcases hmid with ⟨h11,h12,h13,h21,h22,h23,h31,h32,h33⟩
  have hs : Q*Q = Matrix.single 0 4 ((Q*Q) 0 4) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.single_apply,
      hc0,hr0,h11,h12,h13,h21,h22,h23,h31,h32,h33]
  have hsingle : Q = Matrix.single 0 4 ((Q*Q) 0 4) := hQ.symm.trans hs
  have hzero (t : k) : (Matrix.single (0 : Fin 5) (4 : Fin 5) t) * Matrix.single 0 4 t = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.single_apply]
  have hsqzero : Q*Q=0 := (congrArg₂ (fun A B : Mat k 5 => A*B) hsingle hsingle).trans (hzero _)
  exact hQ.symm.trans hsqzero

#eval "CHECKPOINT before 3029: fourSplit_of_separator"

set_option maxHeartbeats 0 in
theorem fourSplit_of_separator {ρ : Rep k G 5} (B : BlockData ρ) (g h : G)
    (u v : Mid k) (hv : pair v u = 1)
    (hag : pair (B.a g) u = 0) (hah : pair (B.a h) u = 0)
    (hbg : pair v (B.b g) = 0) (hbh : pair v (B.b h) = 0)
    (hd : MiddleDetect (B.a g) (B.a h) (B.b g) (B.b h) u v) : FourSplit ρ := by
  let P := middleOuter u v
  let E : Mat k 5 := 1-P
  have hP : P*P=P := middleOuter_idem u v hv
  have hE : E*E=E := by
    change (1-P)*(1-P)=1-P
    rw [sub_mul,mul_sub,mul_sub,hP] <;> simp
  let H : Subgroup G := {
    carrier := {t | Commute P (ρ t : Mat k 5)}
    one_mem' := by change Commute P (ρ 1 : Mat k 5); rw [map_one,Units.val_one]; exact Commute.one_right _
    mul_mem' := by
      intro x y hx hy
      change Commute P (ρ x : Mat k 5) at hx
      change Commute P (ρ y : Mat k 5) at hy
      change Commute P (ρ (x*y) : Mat k 5)
      rw [map_mul,Units.val_mul]
      exact hx.mul_right hy
    inv_mem' := by
      intro x hx
      change Commute P (ρ x : Mat k 5) at hx
      change Commute P (ρ x⁻¹ : Mat k 5)
      rw [map_inv]
      change P * (↑((ρ x)⁻¹) : Mat k 5) = (↑((ρ x)⁻¹) : Mat k 5) * P
      calc
        _ = (↑((ρ x)⁻¹) : Mat k 5) * ((↑(ρ x) : Mat k 5) * P) * (↑((ρ x)⁻¹) : Mat k 5) := by simp [← mul_assoc]
        _ = (↑((ρ x)⁻¹) : Mat k 5) * (P * (↑(ρ x) : Mat k 5)) * (↑((ρ x)⁻¹) : Mat k 5) := by rw [← hx.eq]
        _ = _ := by simp [mul_assoc] }
  have hmem (t : G) (ha : pair (B.a t) u = 0) (hb : pair v (B.b t) = 0) : t ∈ H := by
    change P * (ρ t : Mat k 5) = (ρ t : Mat k 5) * P
    rw [B.form t]
    exact (middleOuter_mul_block _ _ _ _ _ hb).trans (block_mul_middleOuter _ _ _ _ _ ha).symm
  have hz : B.z ∈ H := by
    change P * (ρ B.z : Mat k 5) = (ρ B.z : Mat k 5) * P
    rw [B.z_form]
    exact (middleOuter_mul_block _ _ _ _ _ (pair_zero_right _)).trans (block_mul_middleOuter _ _ _ _ _ (pair_zero_left _)).symm
  have hg : g ∈ H := hmem g hag hbg
  have hh : h ∈ H := hmem h hah hbh
  have hEc (t : H) : Commute E (ρ (t : G) : Mat k 5) :=
    (Commute.one_left _).sub_left (show Commute P (ρ (t : G) : Mat k 5) from t.property)
  refine ⟨H,E,hE,middleOuter_complement_rank u v hv,fun t => (hEc t).eq,?_⟩
  intro Q hQ hEQ hQE hQc
  have hQz := hQc ⟨B.z,hz⟩
  have hQg := hQc ⟨g,hg⟩
  have hQh := hQc ⟨h,hh⟩
  change Q * (ρ B.z : Mat k 5) = (ρ B.z : Mat k 5) * Q at hQz
  change Q * (ρ g : Mat k 5) = (ρ g : Mat k 5) * Q at hQg
  change Q * (ρ h : Mat k 5) = (ρ h : Mat k 5) * Q at hQh
  rw [B.z_form] at hQz
  rw [B.form g] at hQg
  rw [B.form h] at hQh
  have hPQ : P*Q=0 := by
    have he : (1-P)*Q=Q := hEQ
    rw [sub_mul,one_mul] at he
    exact sub_eq_self.mp he
  have hQP : Q*P=0 := by
    have he : Q*(1-P)=Q := hQE
    rw [mul_sub,mul_one] at he
    exact sub_eq_self.mp he
  obtain ⟨hcol,_,_⟩ := commute_z_entries Q hQz
  have hscalar : Q 0 0 * Q 0 0 = Q 0 0 := by
    have he := congrArg (fun M : Mat k 5 => M 0 0) hQ
    have h10 := hcol 1 (by decide)
    have h20 := hcol 2 (by decide)
    have h30 := hcol 3 (by decide)
    have h40 := hcol 4 (by decide)
    simpa [Matrix.mul_apply,Fin.sum_univ_succ,h10,h20,h30,h40] using he
  have hs : Q 0 0 = 0 ∨ Q 0 0 = 1 := by
    have he : Q 0 0 * (Q 0 0 - 1) = 0 := by rw [mul_sub,mul_one,hscalar,sub_self]
    exact (mul_eq_zero.mp he).imp id sub_eq_zero.mp
  rcases hs with hs | hs
  · exact Or.inl (corner_zero_of_first_zero Q _ _ _ _ u v _ _ hv hd hQ hs hQz hQg hQh hPQ hQP)
  · let R := E-Q
    have hR : R*R=R := by
      change (E-Q)*(E-Q)=E-Q
      calc
        (E-Q)*(E-Q) = E*(E-Q) - Q*(E-Q) := sub_mul E Q (E-Q)
        _ = (E*E - E*Q) - (Q*E - Q*Q) :=
          congrArg₂ (fun A B : Mat k 5 => A-B) (mul_sub E E Q) (mul_sub Q E Q)
        _ = E-Q := by rw [hE,hEQ,hQE,hQ,sub_self,sub_zero]
    have hr00 : R 0 0 = 0 := by simp [R,E,P,middleOuter,hs]
    have hRc (t : H) : Commute R (ρ (t : G) : Mat k 5) :=
      (hEc t).sub_left (show Commute Q (ρ (t : G) : Mat k 5) from hQc t)
    have hrz := (hRc ⟨B.z,hz⟩).eq
    have hrg := (hRc ⟨g,hg⟩).eq
    have hrh := (hRc ⟨h,hh⟩).eq
    change R * (ρ B.z : Mat k 5) = (ρ B.z : Mat k 5) * R at hrz
    change R * (ρ g : Mat k 5) = (ρ g : Mat k 5) * R at hrg
    change R * (ρ h : Mat k 5) = (ρ h : Mat k 5) * R at hrh
    rw [B.z_form] at hrz
    rw [B.form g] at hrg
    rw [B.form h] at hrh
    have hPR : P*R=0 := by change P*(1-P-Q)=0; rw [mul_sub,mul_sub,mul_one,hP,hPQ,sub_self,sub_zero]
    have hRP : R*P=0 := by change (1-P-Q)*P=0; rw [sub_mul,sub_mul,one_mul,hP,hQP,sub_self,sub_zero]
    have hrzero := corner_zero_of_first_zero R _ _ _ _ u v _ _ hv hd hR hr00 hrz hrg hrh hPR hRP
    exact Or.inr (sub_eq_zero.mp hrzero).symm

end FourSplitConstruction

section SelectionFinish
variable {k G : Type*} [Field k] [CharP k 2] [Group G]

#eval "CHECKPOINT before 3135: fourSplit_row_cross"

/-- Independent a-vectors and proportional b-vectors give a four-summand. -/
theorem fourSplit_row_cross {ρ : Rep k G 5} (B : BlockData ρ) (g h : G)
    (ha : cross3 (B.a g) (B.a h) ≠ 0)
    (hb : ∃ t : k, B.b h = t • B.b g)
    (hab : B.b g = 0 ∨ pair (B.a g) (B.b g) ≠ 0) : FourSplit ρ := by
  let u := cross3 (B.a g) (B.a h)
  have hau : pair (B.a g) u = 0 := cross3_orth_left _ _
  have hahu : pair (B.a h) u = 0 := cross3_orth_right _ _
  obtain ⟨v,hvu,hvb⟩ := separator_adjust (B.a g) (B.b g) u ha hau hab
  obtain ⟨t,ht⟩ := hb
  have hvbh : pair v (B.b h) = 0 := by rw [ht,pair_smul_right,hvb,mul_zero]
  apply fourSplit_of_separator B g h u v hvu hau hahu hvb hvbh
  left
  exact cross3_detect _ _ u v rfl ha hvu

#eval "CHECKPOINT before 3150: fourSplit_col_cross"

/-- The dual case: independent b-vectors and proportional a-vectors. -/
theorem fourSplit_col_cross {ρ : Rep k G 5} (B : BlockData ρ) (g h : G)
    (hb : cross3 (B.b g) (B.b h) ≠ 0)
    (ha : ∃ t : k, B.a h = t • B.a g)
    (hab : B.a g = 0 ∨ pair (B.b g) (B.a g) ≠ 0) : FourSplit ρ := by
  let v := cross3 (B.b g) (B.b h)
  have hbg : pair (B.b g) v = 0 := cross3_orth_left _ _
  have hbh : pair (B.b h) v = 0 := cross3_orth_right _ _
  obtain ⟨u,huv,hua⟩ := separator_adjust (B.b g) (B.a g) v hb hbg hab
  obtain ⟨t,ht⟩ := ha
  have huah : pair u (B.a h) = 0 := by rw [ht,pair_smul_right,hua,mul_zero]
  have hvu : pair v u = 1 := (pair_symm v u).trans huv
  apply fourSplit_of_separator B g h u v hvu
    ((pair_symm _ _).trans hua) ((pair_symm _ _).trans huah)
    ((pair_symm _ _).trans hbg) ((pair_symm _ _).trans hbh)
  right
  intro w hwg hwh hwu
  exact cross3_detect _ _ v u rfl hb huv w
    ((pair_symm _ _).trans hwg) ((pair_symm _ _).trans hwh) ((pair_symm _ _).trans hwu)

#eval "CHECKPOINT before 3170: fourSplit_cross_det"

/-- In the two-independent-pairs case a nonzero pairing determinant gives FourSplit. -/
theorem fourSplit_cross_det {ρ : Rep k G 5} (B : BlockData ρ) (g h : G)
    (hd : pair (B.a g) (B.b g) * pair (B.a h) (B.b h) ≠
      pair (B.a g) (B.b h) * pair (B.a h) (B.b g)) : FourSplit ρ := by
  let u := cross3 (B.a g) (B.a h)
  let w := cross3 (B.b g) (B.b h)
  have hp : pair w u ≠ 0 := by
    rw [pair_symm w u]
    change pair (cross3 (B.a g) (B.a h)) (cross3 (B.b g) (B.b h)) ≠ 0
    rw [cross3_cross_pair]
    exact sub_ne_zero.mpr hd
  let v := (pair w u)⁻¹ • w
  have hv : pair v u = 1 := by
    change pair ((pair w u)⁻¹ • w) u = 1
    rw [pair_smul_left,inv_mul_cancel₀ hp]
  have hu : u ≠ 0 := by intro he; rw [he,pair_zero_right] at hp; exact hp rfl
  have hb (t : Mid k) (ht : pair t w = 0) : pair v t = 0 := by
    rw [show v = (pair w u)⁻¹ • w from rfl,pair_smul_left,pair_symm w t,ht,mul_zero]
  apply fourSplit_of_separator B g h u v hv
    (cross3_orth_left _ _) (cross3_orth_right _ _)
    (hb _ (cross3_orth_left _ _)) (hb _ (cross3_orth_right _ _))
  left
  exact cross3_detect _ _ u v rfl hu hv

#eval "CHECKPOINT before 3195: scalar_lines_contradict_indecomp"

/-- If all rows and columns lie in the two lines determined by one element,
then a trivial middle summand splits off. -/
theorem scalar_lines_contradict_indecomp {ρ : Rep k G 5} (B : BlockData ρ)
    (hρ : Indecomp ρ) (g : G) (ha : B.a g ≠ 0)
    (hab : B.b g = 0 ∨ pair (B.a g) (B.b g) ≠ 0)
    (hA : ∀ h : G, ∃ t : k, B.a h = t • B.a g)
    (hB : ∀ h : G, ∃ t : k, B.b h = t • B.b g) : False := by
  obtain ⟨w,hw⟩ := exists_cross3_nonzero (B.a g) ha
  let u := cross3 (B.a g) w
  have hau : pair (B.a g) u = 0 := cross3_orth_left _ _
  obtain ⟨v,hvu,hvb⟩ := separator_adjust (B.a g) (B.b g) u hw hau hab
  apply block_indecomp_no_middle_split B hρ u v hvu
  · intro h
    obtain ⟨t,ht⟩ := hA h
    rw [ht,pair_smul_left,hau,mul_zero]
  · intro h
    obtain ⟨t,ht⟩ := hB h
    rw [ht,pair_smul_right,hvb,mul_zero]

#eval "CHECKPOINT before 3212: scalar_lines_contradict_indecomp_dual"

theorem scalar_lines_contradict_indecomp_dual {ρ : Rep k G 5} (B : BlockData ρ)
    (hρ : Indecomp ρ) (g : G) (hb : B.b g ≠ 0)
    (hab : B.a g = 0 ∨ pair (B.b g) (B.a g) ≠ 0)
    (hA : ∀ h : G, ∃ t : k, B.a h = t • B.a g)
    (hB : ∀ h : G, ∃ t : k, B.b h = t • B.b g) : False := by
  obtain ⟨w,hw⟩ := exists_cross3_nonzero (B.b g) hb
  let v := cross3 (B.b g) w
  have hbv : pair (B.b g) v = 0 := cross3_orth_left _ _
  obtain ⟨u,huv,hua⟩ := separator_adjust (B.b g) (B.a g) v hw hbv hab
  apply block_indecomp_no_middle_split B hρ u v ((pair_symm _ _).trans huv)
  · intro h
    obtain ⟨t,ht⟩ := hA h
    rw [ht,pair_smul_left,pair_symm (B.a g) u,hua,mul_zero]
  · intro h
    obtain ⟨t,ht⟩ := hB h
    rw [ht,pair_smul_right,pair_symm v (B.b g),hbv,mul_zero]

#eval "CHECKPOINT before 3230: subgroup_selection_mixed"

/-- Selection when some group element has both nonzero blocks. -/
theorem subgroup_selection_mixed {ρ : Rep k G 5} (B : BlockData ρ)
    (hρ : Indecomp ρ) (hNo : NoRankTwo ρ) (g : G)
    (ha : B.a g ≠ 0) (hb : B.b g ≠ 0) : FourSplit ρ ∨ Nonempty (PairCase B) := by
  have hgg := block_noRankTwo_pair B hNo g ha hb
  by_cases hex : ∃ h : G, cross3 (B.a g) (B.a h) ≠ 0 ∨ cross3 (B.b g) (B.b h) ≠ 0
  · obtain ⟨h,hh⟩ := hex
    by_cases hA : cross3 (B.a g) (B.a h) = 0
    · have hB := hh.resolve_left (fun hn => hn hA)
      exact Or.inl (fourSplit_col_cross B g h hB ((cross3_eq_zero_iff_smul _ _ ha).1 hA)
        (Or.inr (fun he => hgg ((pair_symm _ _).trans he))))
    · by_cases hB : cross3 (B.b g) (B.b h) = 0
      · exact Or.inl (fourSplit_row_cross B g h hA ((cross3_eq_zero_iff_smul _ _ hb).1 hB) (Or.inr hgg))
      · by_cases hd : pair (B.a g) (B.b g) * pair (B.a h) (B.b h) =
            pair (B.a g) (B.b h) * pair (B.a h) (B.b g)
        · right
          have ha' : B.a h ≠ 0 := by
            intro hz
            exact hA ((cross3_eq_zero_iff_smul _ _ ha).2 ⟨0, by rw [hz,zero_smul]⟩)
          have hb' : B.b h ≠ 0 := by
            intro hz
            exact hB ((cross3_eq_zero_iff_smul _ _ hb).2 ⟨0, by rw [hz,zero_smul]⟩)
          refine ⟨⟨g,h,hgg,block_noRankTwo_pair B hNo h ha' hb',?_,?_,hd⟩⟩
          · intro t ht
            exact hA ((cross3_eq_zero_iff_smul _ _ ha).2 ⟨t,ht⟩)
          · intro t ht
            exact hB ((cross3_eq_zero_iff_smul _ _ hb).2 ⟨t,ht⟩)
        · exact Or.inl (fourSplit_cross_det B g h hd)
  · exfalso
    apply scalar_lines_contradict_indecomp B hρ g ha (Or.inr hgg)
    · intro h
      apply (cross3_eq_zero_iff_smul _ _ ha).1
      by_contra hn
      exact hex ⟨h,Or.inl hn⟩
    · intro h
      apply (cross3_eq_zero_iff_smul _ _ hb).1
      by_contra hn
      exact hex ⟨h,Or.inr hn⟩

#eval "CHECKPOINT before 3269: subgroup_selection_pure_a"

/-- A nonzero a-block and identically zero b-blocks force FourSplit. -/
theorem subgroup_selection_pure_a {ρ : Rep k G 5} (B : BlockData ρ)
    (hρ : Indecomp ρ) (g : G) (ha : B.a g ≠ 0) (hB : ∀ h : G, B.b h = 0) : FourSplit ρ := by
  by_cases he : ∃ h : G, cross3 (B.a g) (B.a h) ≠ 0
  · obtain ⟨h,hh⟩ := he
    apply fourSplit_row_cross B g h hh _ (Or.inl (hB g))
    exact ⟨0, by rw [hB h,zero_smul]⟩
  · exfalso
    apply scalar_lines_contradict_indecomp B hρ g ha (Or.inl (hB g))
    · intro h
      apply (cross3_eq_zero_iff_smul _ _ ha).1
      by_contra hn
      exact he ⟨h,hn⟩
    · intro h
      exact ⟨0, by rw [hB h,zero_smul]⟩

#eval "CHECKPOINT before 3284: subgroup_selection_pure_b"

theorem subgroup_selection_pure_b {ρ : Rep k G 5} (B : BlockData ρ)
    (hρ : Indecomp ρ) (g : G) (hb : B.b g ≠ 0) (hA : ∀ h : G, B.a h = 0) : FourSplit ρ := by
  by_cases he : ∃ h : G, cross3 (B.b g) (B.b h) ≠ 0
  · obtain ⟨h,hh⟩ := he
    apply fourSplit_col_cross B g h hh _ (Or.inl (hA g))
    exact ⟨0, by rw [hA h,zero_smul]⟩
  · exfalso
    apply scalar_lines_contradict_indecomp_dual B hρ g hb (Or.inl (hA g))
    · intro h
      exact ⟨0, by rw [hA h,zero_smul]⟩
    · intro h
      apply (cross3_eq_zero_iff_smul _ _ hb).1
      by_contra hn
      exact he ⟨h,hn⟩

#eval "CHECKPOINT before 3301: subgroup_selection"

set_option maxHeartbeats 0 in
/-- Subgroup selection, with precisely the statement of the original draft. -/
theorem subgroup_selection
    (ρ : Rep k G 5) (hρ : Indecomp ρ) (hNo : NoRankTwo ρ)
    (B : BlockData ρ) : FourSplit ρ ∨ Nonempty (PairCase B) := by
  classical
  by_cases hm : ∃ g : G, B.a g ≠ 0 ∧ B.b g ≠ 0
  · obtain ⟨g,ha,hb⟩ := hm
    exact subgroup_selection_mixed B hρ hNo g ha hb
  · by_cases ha : ∃ g : G, B.a g ≠ 0
    · obtain ⟨g,hg⟩ := ha
      have hbg : B.b g = 0 := by
        by_contra hn
        exact hm ⟨g,hg,hn⟩
      have hb : ∀ h : G, B.b h = 0 := by
        intro h
        by_contra hbh
        have hah : B.a h = 0 := by
          by_contra hn
          exact hm ⟨h,hn,hbh⟩
        apply hm
        refine ⟨g*h,?_,?_⟩
        · rw [block_a_mul,hah,add_zero]
          exact hg
        · rw [block_b_mul,hbg,zero_add]
          exact hbh
      exact Or.inl (subgroup_selection_pure_a B hρ g hg hb)
    · have hA : ∀ h : G, B.a h = 0 := by
        intro h
        by_contra hn
        exact ha ⟨h,hn⟩
      by_cases hb : ∃ g : G, B.b g ≠ 0
      · obtain ⟨g,hg⟩ := hb
        exact Or.inl (subgroup_selection_pure_b B hρ g hg hA)
      · exfalso
        have hB : ∀ h : G, B.b h = 0 := by
          intro h
          by_contra hn
          exact hb ⟨h,hn⟩
        let u : Mid k := ![1,0,0]
        have hu : pair u u = 1 := by simp [u,pair,Fin.sum_univ_succ]
        apply block_indecomp_no_middle_split B hρ u u hu
        · intro h; rw [hA h,pair_zero_left]
        · intro h; rw [hB h,pair_zero_right]

end SelectionFinish
end
end WeakBensonDim5


/-! Round 8: explicit reduction along the central rank-one involution.
The reduced projector on Mat_3 is obtained by taking the middle block.
For an element of order four, the two types of cycles (fixed cycles and
cycles in the image of its conjugation difference) distinguish the two
parts of the adjoint action of its middle rank-one operator. -/
namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module
open scoped BigOperators

section PairHomology
variable {k : Type*} [Field k] [CharP k 2]

#eval "CHECKPOINT before 3363: midCut"

/-- The middle block and its extension by zero. -/
def midCut : Mat k 5 →ₗ[k] Mat k 3 where
  toFun X i j := X (midIndex i) (midIndex j)
  map_add' X Y := rfl
  map_smul' t X := rfl

@[simp] theorem midCut_apply (X : Mat k 5) (i j : Fin 3) :
    midCut X i j = X (midIndex i) (midIndex j) := rfl

#eval "CHECKPOINT before 3371: midLift"

def midLift : Mat k 3 →ₗ[k] Mat k 5 where
  toFun X := !![0,0,0,0,0;
                0,X 0 0,X 0 1,X 0 2,0;
                0,X 1 0,X 1 1,X 1 2,0;
                0,X 2 0,X 2 1,X 2 2,0;
                0,0,0,0,0]
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' t X := by ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp] theorem midLift_apply (X : Mat k 3) :
    midLift X = !![0,0,0,0,0;
                0,X 0 0,X 0 1,X 0 2,0;
                0,X 1 0,X 1 1,X 1 2,0;
                0,X 2 0,X 2 1,X 2 2,0;
                0,0,0,0,0] := rfl

@[simp] theorem midCut_lift (X : Mat k 3) : midCut (midLift X) = X := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

#eval "CHECKPOINT before 3392: zDiff"

/-- Difference of conjugation by the central involution and the identity. -/
def zDiff : EndMat k 5 :=
  LinearMap.mulRight k (block5 0 0 1) * LinearMap.mulLeft k (block5 0 0 1) - 1

#eval "CHECKPOINT before 3395: zDiff_apply"

theorem zDiff_apply (X : Mat k 5) : zDiff X = block5 0 0 1 * X * block5 0 0 1 - X := rfl

#eval "CHECKPOINT before 3398: zHomotopy"

/-- A contracting homotopy for the two outer coordinates. -/
def zHomotopy : EndMat k 5 where
  toFun X := !![0,0,0,0,0;
                X 1 4,0,0,0,0;
                X 2 4,0,0,0,0;
                X 3 4,0,0,0,0;
                X 0 0,X 0 1,X 0 2,X 0 3,X 0 4 + X 0 0]
  map_add' X Y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' t X := by ext i j; fin_cases i <;> fin_cases j <;> simp [smul_eq_mul] <;> ring

@[simp] theorem zHomotopy_apply (X : Mat k 5) :
    zHomotopy X = !![0,0,0,0,0;
                X 1 4,0,0,0,0;
                X 2 4,0,0,0,0;
                X 3 4,0,0,0,0;
                X 0 0,X 0 1,X 0 2,X 0 3,X 0 4 + X 0 0] := rfl

#eval "CHECKPOINT before 3415: sandwich5_entry"

/-- Expand the scalar entries before the matrix-notation simp rules fire. -/
theorem sandwich5_entry (A Y B : Mat k 5) (i j : Fin 5) :
    (A * Y * B - Y) i j =
      (∑ l : Fin 5, (∑ t : Fin 5, A i t * Y t l) * B l j) - Y i j := by
  simp only [Matrix.sub_apply, Matrix.mul_apply]

#eval "CHECKPOINT before 3421: zDiff_formula"

set_option maxHeartbeats 0 in
theorem zDiff_formula (X : Mat k 5) : zDiff X =
    !![X 4 0,X 4 1,X 4 2,X 4 3,X 4 4 + X 0 0 + X 4 0;
       0,0,0,0,X 1 0;
       0,0,0,0,X 2 0;
       0,0,0,0,X 3 0;
       0,0,0,0,X 4 0] := by
  rw [zDiff_apply]
  ext i j
  rw [sandwich5_entry]
  fin_cases i <;> fin_cases j <;>
    simp [block5,Fin.sum_univ_succ] <;> ring

#eval "CHECKPOINT before 3434: zDiff_sq"

set_option maxHeartbeats 0 in
theorem zDiff_sq : (zDiff : EndMat k 5) * zDiff = 0 := by
  apply LinearMap.ext
  intro X
  change zDiff (zDiff X) = 0
  rw [zDiff_formula, zDiff_formula]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CharTwo.add_self_eq_zero]

#eval "CHECKPOINT before 3443: zModel"

set_option maxHeartbeats 0 in
def zModel : HomologyModel (zDiff : EndMat k 5) (Mat k 3) where
  incl := midLift
  proj := midCut
  homotopy := zHomotopy
  retract := LinearMap.ext midCut_lift
  cycles := by
    apply LinearMap.ext
    intro X
    change zDiff (midLift X) = 0
    rw [zDiff_formula]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [midLift_apply]
  boundaries := by
    apply LinearMap.ext
    intro X
    change midCut (zDiff X) = 0
    rw [zDiff_formula]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  decompose := by
    apply LinearMap.ext
    intro X
    change zDiff (zHomotopy X) + zHomotopy (zDiff X) + midLift (midCut X) = X
    rw [zDiff_formula, zDiff_formula]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [zHomotopy_apply,midLift_apply,midCut_apply,midIndex,CharTwo.add_self_eq_zero] <;>
      ring_nf <;> simp [show (2 : k) = 0 from (CharP.cast_eq_zero_iff k 2 2).2 (dvd_refl 2)]

#eval "CHECKPOINT before 3473: zDiff_cycle"

/-- The cycles are precisely the endomorphisms commuting with z. -/
theorem zDiff_cycle (X : Mat k 5) : zDiff X = 0 ↔
    X * block5 0 0 1 = block5 0 0 1 * X := by
  have hz : (block5 0 0 (1:k)) * block5 0 0 1 = 1 := by
    rw [block5_sq,pair_zero_left,block5_zero]
  rw [zDiff_apply,sub_eq_zero]
  constructor
  · intro h
    have he := congrArg (fun M : Mat k 5 => M * block5 0 0 1) h
    simpa [mul_assoc,hz] using he.symm
  · intro h
    rw [← h,mul_assoc,hz,mul_one]

#eval "CHECKPOINT before 3486: zReduce_cycle"

/-- A map commuting with z induces a map on the middle block of every cycle. -/
theorem zReduce_cycle (F : EndMat k 5) (hc : Commute F zDiff)
    (X : Mat k 5) (hX : zDiff X = 0) :
    midCut (F X) = (zModel.reduce F) (midCut X) := by
  have h := (zModel : HomologyModel (zDiff : EndMat k 5) (Mat k 3)).decompose_apply X
  change zDiff (zHomotopy X) + zHomotopy (zDiff X) + midLift (midCut X) = X at h
  rw [hX,map_zero,add_zero] at h
  have he := congrArg (fun Y : Mat k 5 => midCut (F Y)) h
  have hcomm : F (zDiff (zHomotopy X)) = zDiff (F (zHomotopy X)) :=
    DFunLike.congr_fun hc.eq _
  have hz : midCut (zDiff (F (zHomotopy X))) = 0 := zModel.proj_D _
  change midCut (F X) = midCut (F (midLift (midCut X)))
  simpa only [map_add,hcomm,hz,zero_add] using he.symm

variable {G : Type*} [Group G]

#eval "CHECKPOINT before 3501: block5_inverse"

theorem block5_inverse (a b : Mid k) (c : k) :
    block5 a b c * block5 a b (c + pair a b) = 1 := by
  rw [block5_mul]
  have ha : a+a=0 := funext fun i => CharTwo.add_self_eq_zero _
  have hb : b+b=0 := funext fun i => CharTwo.add_self_eq_zero _
  rw [ha,hb,← add_assoc c c,CharTwo.add_self_eq_zero,zero_add,
    CharTwo.add_self_eq_zero,block5_zero]

#eval "CHECKPOINT before 3509: block_rep_inverse"

theorem block_rep_inverse (ρ : Rep k G 5) (B : BlockData ρ) (g : G) :
    (↑((ρ g)⁻¹) : Mat k 5) = block5 (B.a g) (B.b g) (B.c g + pair (B.a g) (B.b g)) := by
  have he := block5_inverse (B.a g) (B.b g) (B.c g)
  rw [← B.form g] at he
  have h := congrArg (fun X : Mat k 5 => (↑((ρ g)⁻¹) : Mat k 5) * X) he
  simpa [← mul_assoc] using h.symm

#eval "CHECKPOINT before 3516: zDiff_rep"

theorem zDiff_rep (ρ : Rep k G 5) (B : BlockData ρ) (X : Mat k 5) :
    zDiff X = conj ρ B.z X - X := by
  have ha : B.a B.z = 0 := by
    funext j
    have h := congrArg (fun X : Mat k 5 => X 0 ⟨j.val+1,by omega⟩)
      ((B.form B.z).symm.trans B.z_form)
    simpa only [block5_a_entry] using h
  have hb : B.b B.z = 0 := by
    funext j
    have h := congrArg (fun X : Mat k 5 => X ⟨j.val+1,by omega⟩ 4)
      ((B.form B.z).symm.trans B.z_form)
    simpa only [block5_b_entry] using h
  have hz : (ρ B.z)^2 = 1 := (block_square_iff B B.z).2 (by rw [ha,pair_zero_left])
  have hi : (ρ B.z)⁻¹ = ρ B.z := by
    apply inv_eq_of_mul_eq_one_left
    simpa only [sq] using hz
  rw [zDiff_apply,conj,hi,B.z_form]

#eval "CHECKPOINT before 3534: zDiff_equivariant"

theorem zDiff_equivariant (ρ : Rep k G 5) (B : BlockData ρ)
    (F : EndMat k 5) (hEq : Equivariant ρ F) : Commute F zDiff := by
  apply LinearMap.ext
  intro X
  change F (zDiff X) = zDiff (F X)
  rw [zDiff_rep ρ B,zDiff_rep ρ B,map_sub,hEq]

#eval "CHECKPOINT before 3542: zReduced_properties"

set_option maxHeartbeats 0 in
theorem zReduced_properties (ρ : Rep k G 5) (B : BlockData ρ)
    (F : EndMat k 5) (hF : TraceProjector F) (hEq : Equivariant ρ F) :
    TraceProjector (zModel.reduce F) ∧ linRank F % 2 = linRank (zModel.reduce F) % 2 := by
  let Q : EndMat k 3 := zModel.reduce F
  have hc := zDiff_equivariant ρ B F hEq
  have hff : F * F = F := LinearMap.ext hF.idem
  have hqq := (zModel : HomologyModel (zDiff : EndMat k 5) (Mat k 3)).reduce_mul F F hc hc
  rw [hff] at hqq
  have hQ : TraceProjector Q := by
    constructor
    · intro X
      exact DFunLike.congr_fun hqq.symm X
    · have hcyc : zDiff (1 : Mat k 5) = 0 := by
        rw [zDiff_cycle]
        simp
      have he := zReduce_cycle F hc 1 hcyc
      have hcut : midCut (1 : Mat k 5) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      rw [hF.kills_one,map_zero,hcut] at he
      exact he.symm
    · intro X
      let Y := F (midLift X)
      have hy : zDiff Y = 0 := by
        change zDiff (F (midLift X)) = 0
        rw [← show F (zDiff (midLift X)) = zDiff (F (midLift X)) from DFunLike.congr_fun hc.eq _,
          show zDiff (midLift X) = 0 from zModel.D_incl X,map_zero]
      obtain ⟨_,_,hd⟩ := commute_z_entries Y ((zDiff_cycle Y).1 hy)
      have ht : Y.trace = 0 := hF.trace_zero _
      change (midCut Y).trace = 0
      simp [Matrix.trace,Fin.sum_univ_succ,midCut_apply,midIndex] at ht ⊢
      rw [hd] at ht
      calc
        _ = Y 4 4 + (Y 1 1 + (Y 2 2 + (Y 3 3 + Y 4 4))) := by
          ring_nf
          simp [show (2 : k) = 0 from (CharP.cast_eq_zero_iff k 2 2).2 (dvd_refl 2)]
        _ = 0 := ht
  have ht := (zModel : HomologyModel (zDiff : EndMat k 5) (Mat k 3)).trace_reduce F hc
  have htf : LinearMap.trace k (Mat k 5) F = (linRank F : k) :=
    (show IsIdempotentElem F from LinearMap.ext hF.idem).isProj_range.trace
  have htq : LinearMap.trace k (Mat k 3) Q = (linRank Q : k) :=
    (show IsIdempotentElem Q from LinearMap.ext hQ.idem).isProj_range.trace
  change LinearMap.trace k (Mat k 5) F = LinearMap.trace k (Mat k 3) Q at ht
  have hiff : linRank F % 2 = 0 ↔ linRank Q % 2 = 0 := by
    constructor
    · intro h
      apply projection_rank_even_of_trace_zero Q hQ.idem
      rw [← ht,htf]
      exact (CharP.cast_eq_zero_iff k 2 _).mpr (Nat.dvd_iff_mod_eq_zero.mpr h)
    · intro h
      apply projection_rank_even_of_trace_zero F hF.idem
      rw [ht,htq]
      exact (CharP.cast_eq_zero_iff k 2 _).mpr (Nat.dvd_iff_mod_eq_zero.mpr h)
  exact ⟨hQ,by change linRank F % 2 = linRank Q % 2; omega⟩

end PairHomology
end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module
open scoped BigOperators
section PairSingle
variable {k : Type*} [Field k] [CharP k 2]

#eval "CHECKPOINT before 3608: outer3"

/-- The outer product b a on the middle space. -/
def outer3 (b a : Mid k) : Mat k 3 := fun i j => b i * a j

#eval "CHECKPOINT before 3610: midRow / 3611: midCol"

def midRow (a : Mid k) (X : Mat k 3) : Mid k := fun j => pair a (fun i => X i j)
def midCol (X : Mat k 3) (b : Mid k) : Mid k := fun i => pair (X i) b

#eval "CHECKPOINT before 3613: diagMiddle"

def diagMiddle (a b : Mid k) (X : Mat k 3) : Mat k 3 :=
  pair a b • X - ad (outer3 b a) X

#eval "CHECKPOINT before 3616: diagCycle"

def diagCycle (a b : Mid k) (X : Mat k 3) : Mat k 5 :=
  let W := diagMiddle a b X
  let t := -pair a (midCol X b)
  !![t,0,0,0,0;
     0,W 0 0,W 0 1,W 0 2,0;
     0,W 1 0,W 1 1,W 1 2,0;
     0,W 2 0,W 2 1,W 2 2,0;
     0,0,0,0,t]

#eval "CHECKPOINT before 3625: offPreimage"

def offPreimage (a b : Mid k) (X : Mat k 3) : Mat k 5 :=
  let u := midCol X b
  let v := midRow a X
  !![0,0,0,0,0;
     u 0,0,0,0,0;
     u 1,0,0,0,0;
     u 2,0,0,0,0;
     0,v 0,v 1,v 2,0]

#eval "CHECKPOINT before 3634: blockDelta"

def blockDelta (a b : Mid k) (c : k) (Y : Mat k 5) : Mat k 5 :=
  block5 a b c * Y * block5 a b (c + pair a b) - Y

#eval "CHECKPOINT before 3637: blockDelta_entry"

theorem blockDelta_entry (a b : Mid k) (c : k) (Y : Mat k 5) (i j : Fin 5) :
    blockDelta a b c Y i j =
      (∑ l : Fin 5, (∑ t : Fin 5, block5 a b c i t * Y t l) *
        block5 a b (c + pair a b) l j) - Y i j := by
  exact sandwich5_entry _ _ _ i j

#eval "CHECKPOINT before 3644: diagCycle_commute"

set_option maxHeartbeats 0 in
theorem diagCycle_commute (a b : Mid k) (c : k) (X : Mat k 3) :
    diagCycle a b X * block5 a b c = block5 a b c * diagCycle a b X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagCycle,diagMiddle,ad_apply,outer3,midCol,pair,block5,Matrix.mul_apply,
      Fin.sum_univ_succ,smul_eq_mul] <;> ring

#eval "CHECKPOINT before 3651: diagCycle_closed"

theorem diagCycle_closed (a b : Mid k) (X : Mat k 3) : zDiff (diagCycle a b X) = 0 := by
  rw [zDiff_formula]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagCycle,CharTwo.add_self_eq_zero]

#eval "CHECKPOINT before 3656: diagCycle_cut"

theorem diagCycle_cut (a b : Mid k) (X : Mat k 3) :
    midCut (diagCycle a b X) = diagMiddle a b X := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

#eval "CHECKPOINT before 3662: offCycle_cut"

set_option maxHeartbeats 0 in
theorem offCycle_cut (a b : Mid k) (c : k) (X : Mat k 3) :
    midCut (blockDelta a b c (offPreimage a b X)) = ad (outer3 b a) X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [midCut_apply,midIndex,blockDelta_entry,offPreimage,block5,midRow,midCol,pair,
      outer3,ad_apply,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

#eval "CHECKPOINT before 3670: offCycle_closed"

set_option maxHeartbeats 0 in
theorem offCycle_closed (a b : Mid k) (c : k) (X : Mat k 3) :
    zDiff (blockDelta a b c (offPreimage a b X)) = 0 := by
  rw [zDiff_formula]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockDelta_entry,offPreimage,block5,midRow,midCol,pair,
      Fin.sum_univ_succ] <;>
    ring_nf <;> simp [show (2 : k) = 0 from (CharP.cast_eq_zero_iff k 2 2).2 (dvd_refl 2)]

#eval "CHECKPOINT before 3680: fixedCycle_ad_zero"

set_option maxHeartbeats 0 in
theorem fixedCycle_ad_zero (a b : Mid k) (c : k) (Y : Mat k 5)
    (hz : zDiff Y = 0) (hg : Y * block5 a b c = block5 a b c * Y) :
    ad (outer3 b a) (midCut Y) = 0 := by
  obtain ⟨hc,hr,hd⟩ := commute_z_entries Y ((zDiff_cycle Y).1 hz)
  have h10 := hc 1 (by decide)
  have h20 := hc 2 (by decide)
  have h30 := hc 3 (by decide)
  have h40 := hc 4 (by decide)
  have h41 := hr 1 (by decide)
  have h42 := hr 2 (by decide)
  have h43 := hr 3 (by decide)
  have ha (j : Fin 3) : midRow a (midCut Y) j = Y 0 0 * a j := by
    have he := congrArg (fun M : Mat k 5 => M 0 (midIndex j)) hg
    fin_cases j <;> simp [midRow,midCut_apply,midIndex,pair,block5,Matrix.mul_apply,
      Fin.sum_univ_succ,h41,h42,h43] at he ⊢ <;>
      linear_combination -he
  have hb (i : Fin 3) : midCol (midCut Y) b i = Y 4 4 * b i := by
    have he := congrArg (fun M : Mat k 5 => M (midIndex i) 4) hg
    fin_cases i <;> simp [midCol,midCut_apply,midIndex,pair,block5,Matrix.mul_apply,
      Fin.sum_univ_succ,h10,h20,h30] at he ⊢ <;>
      linear_combination he
  have hm (i j : Fin 3) : (ad (outer3 b a) (midCut Y)) i j =
      b i * midRow a (midCut Y) j + midCol (midCut Y) b i * a j := by
    simp [ad_apply,outer3,midRow,midCol,pair,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
  ext i j
  rw [hm,ha,hb,hd]
  change b i * (Y 4 4 * a j) + Y 4 4 * b i * a j = 0
  rw [show b i * (Y 4 4 * a j) = Y 4 4 * b i * a j by ring,CharTwo.add_self_eq_zero]

#eval "CHECKPOINT before 3710: blockDelta_col0"

/-- The three middle entries of the first column of a conjugation difference. -/
theorem blockDelta_col0 (a b : Mid k) (c : k) (Y : Mat k 5) (i : Fin 3) :
    blockDelta a b c Y (midIndex i) 0 = b i * Y 4 0 := by
  fin_cases i <;> simp [blockDelta_entry,block5,midIndex,Fin.sum_univ_succ] <;> ring

#eval "CHECKPOINT before 3714: blockDelta_diag0"

theorem blockDelta_diag0 (a b : Mid k) (c : k) (Y : Mat k 5) :
    blockDelta a b c Y 0 0 = pair a (fun i => Y (midIndex i) 0) + c * Y 4 0 := by
  simp [blockDelta_entry,block5,midIndex,pair,Fin.sum_univ_succ] <;> ring

#eval "CHECKPOINT before 3718: blockDelta_diag4"

theorem blockDelta_diag4 (a b : Mid k) (c : k) (Y : Mat k 5) :
    blockDelta a b c Y 4 4 = pair (fun j => Y 4 (midIndex j)) b + (c+pair a b)*Y 4 0 := by
  simp [blockDelta_entry,block5,midIndex,pair,Fin.sum_univ_succ] <;> ring

#eval "CHECKPOINT before 3723: blockDelta_cut"

set_option maxHeartbeats 0 in
theorem blockDelta_cut (a b : Mid k) (c : k) (Y : Mat k 5) (hY : Y 4 0 = 0) :
    midCut (blockDelta a b c Y) = outer3 b (fun j => Y 4 (midIndex j)) +
      outer3 (fun i => Y (midIndex i) 0) a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [midCut_apply,blockDelta_entry,block5,midIndex,outer3,Fin.sum_univ_succ,hY] <;> ring

#eval "CHECKPOINT before 3731: outer_ad_formula"

set_option maxHeartbeats 0 in
theorem outer_ad_formula (a b u v : Mid k) :
    ad (outer3 b a) (outer3 b v + outer3 u a) =
      pair a b • (outer3 b v + outer3 u a) + (pair a u + pair v b) • outer3 b a := by
  ext i j
  simp [ad_apply,outer3,pair,Matrix.mul_apply,Fin.sum_univ_succ,smul_eq_mul] <;> ring

#eval "CHECKPOINT before 3738: imageCycle_ad_scalar"

/-- A closed conjugation difference belongs to the other middle block. -/
theorem imageCycle_ad_scalar (a b : Mid k) (c : k) (Y : Mat k 5)
    (hb : b ≠ 0) (hz : zDiff (blockDelta a b c Y) = 0) :
    ad (outer3 b a) (midCut (blockDelta a b c Y)) =
      pair a b • midCut (blockDelta a b c Y) := by
  obtain ⟨hcol,_,hd⟩ := commute_z_entries _ ((zDiff_cycle _).1 hz)
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, b i ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  have he := hcol (midIndex i) (by fin_cases i <;> decide)
  rw [blockDelta_col0] at he
  have hY : Y 4 0 = 0 := (mul_eq_zero.mp he).resolve_left hi
  simp only [blockDelta_diag0,blockDelta_diag4,hY,mul_zero,add_zero] at hd
  rw [blockDelta_cut _ _ _ _ hY,outer_ad_formula,hd,CharTwo.add_self_eq_zero,zero_smul,add_zero]

variable {G : Type*} [Group G]

#eval "CHECKPOINT before 3754: blockDelta_rep"

theorem blockDelta_rep (ρ : Rep k G 5) (B : BlockData ρ) (g : G) (X : Mat k 5) :
    blockDelta (B.a g) (B.b g) (B.c g) X = conj ρ g X - X := by
  rw [blockDelta,conj,B.form g,block_rep_inverse ρ B g]

#eval "CHECKPOINT before 3760: reduced_commutes_outer"

set_option maxHeartbeats 0 in
/-- The induced projector commutes with the adjoint of b_g a_g. -/
theorem reduced_commutes_outer (ρ : Rep k G 5) (B : BlockData ρ) (g : G)
    (hpair : pair (B.a g) (B.b g) ≠ 0)
    (F : EndMat k 5) (hEq : Equivariant ρ F) (X : Mat k 3) :
    (zModel.reduce F) (ad (outer3 (B.b g) (B.a g)) X) =
      ad (outer3 (B.b g) (B.a g)) ((zModel.reduce F) X) := by
  let a := B.a g
  let b := B.b g
  let c := B.c g
  let s := pair a b
  let P := outer3 b a
  let Q : EndMat k 3 := zModel.reduce F
  have hs : s ≠ 0 := hpair
  have hb : b ≠ 0 := by
    intro h
    exact hs (by simp [s,h])
  have hc := zDiff_equivariant ρ B F hEq
  have hclosed (Y : Mat k 5) (hY : zDiff Y = 0) : zDiff (F Y) = 0 := by
    rw [← show F (zDiff Y) = zDiff (F Y) from DFunLike.congr_fun hc.eq Y,hY,map_zero]
  have hT (Y : Mat k 5) : F (blockDelta a b c Y) = blockDelta a b c (F Y) := by
    change F (blockDelta (B.a g) (B.b g) (B.c g) Y) =
      blockDelta (B.a g) (B.b g) (B.c g) (F Y)
    simp only [blockDelta_rep ρ B g,map_sub,hEq g Y]
  let V := diagCycle a b X
  have hv : zDiff V = 0 := diagCycle_closed a b X
  have hvg : Commute V (↑(ρ g) : Mat k 5) := by
    change V * ↑(ρ g) = ↑(ρ g) * V
    rw [B.form g]
    exact diagCycle_commute a b c X
  have hFvg : F V * block5 a b c = block5 a b c * F V := by
    change F V * block5 (B.a g) (B.b g) (B.c g) =
      block5 (B.a g) (B.b g) (B.c g) * F V
    rw [← B.form g]
    apply (conj_fixed_iff (ρ g) (F V)).1
    change conj ρ g (F V) = F V
    rw [← hEq,show conj ρ g V = V from (conj_fixed_iff (ρ g) V).2 hvg]
  have hdiag := fixedCycle_ad_zero a b c (F V) (hclosed V hv) hFvg
  rw [zReduce_cycle F hc V hv,show midCut V = diagMiddle a b X from diagCycle_cut a b X] at hdiag
  change ad P (Q (s • X - ad P X)) = 0 at hdiag
  let W := offPreimage a b X
  let Z := blockDelta a b c W
  have hz : zDiff Z = 0 := offCycle_closed a b c X
  have hfz : zDiff (blockDelta a b c (F W)) = 0 := by
    rw [← hT W]
    exact hclosed Z hz
  have hoff := imageCycle_ad_scalar a b c (F W) hb hfz
  rw [← hT W] at hoff
  change ad P (midCut (F Z)) = s • midCut (F Z) at hoff
  rw [zReduce_cycle F hc Z hz,show midCut Z = ad P X from offCycle_cut a b c X] at hoff
  change ad P (Q (ad P X)) = s • Q (ad P X) at hoff
  rw [map_sub,map_smul,map_sub,map_smul,hoff] at hdiag
  have he : s • (ad P (Q X) - Q (ad P X)) = 0 := by
    rw [smul_sub]
    exact hdiag
  exact (sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hs)).symm

end PairSingle
end
end WeakBensonDim5

namespace WeakBensonDim5
noncomputable section
open Matrix LinearMap Module
open scoped BigOperators
section PairFinish
variable {k : Type*} [Field k] [CharP k 2]

#eval "CHECKPOINT before 3829: ad_square_zero_exact"

-- Abstract homotopy argument: avoid reducing concrete matrix representations
-- inside the nested endomorphism spaces.
section AdExactAbstract
variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

set_option maxHeartbeats 2000000 in
theorem ad_square_zero_exact_end (D T : Module.End k V)
    (hs : D * D = 0) (hn : D ≠ 0) (hd : Module.finrank k V = 3)
    (ht : LinearMap.trace k V T = 0) (hc : Commute T D) :
    ∃ Y : Module.End k V, D * Y + Y * D = T := by
  have hr := HomologyModel.rank_one_of_nontrivial_square_zero D hs hn hd
  obtain ⟨H, ⟨A⟩, hH⟩ := exists_homology_model D hs
  have h1 : Module.finrank k H = 1 := by omega
  have hred : A.reduce T = 0 :=
    one_dim_trace_detects h1 _ ((A.trace_reduce T hc).symm.trans ht)
  let P : Module.End k V := A.incl ∘ₗ A.proj
  let S : Module.End k V := A.homotopy
  have hdec : D * S + S * D + P = 1 := A.decompose
  have hDP : D * P = 0 := by
    apply LinearMap.ext
    intro x
    exact A.D_incl (A.proj x)
  have hPD : P * D = 0 := by
    apply LinearMap.ext
    intro x
    change A.incl (A.proj (D x)) = 0
    rw [A.proj_D, map_zero]
  have hPTP : P * T * P = 0 := by
    apply LinearMap.ext
    intro x
    change A.incl (A.reduce T (A.proj x)) = 0
    rw [hred, LinearMap.zero_apply, map_zero]
  have hPTD : P * T * D = 0 := by
    rw [mul_assoc P T D, hc.eq, ← mul_assoc P D T, hPD, zero_mul]
  have hPTS : P * T * (S * D) = P * T := by
    calc
      _ = P * T * (D * S + S * D + P) := by
        rw [mul_add, mul_add, ← mul_assoc (P * T) D, hPTD,
          zero_mul, zero_add, hPTP, add_zero]
      _ = _ := by rw [hdec, mul_one]
  refine ⟨S * T + P * T * S, ?_⟩
  calc
    _ = D * S * T + (D * P) * T * S + S * (T * D) + P * T * (S * D) := by
      simp only [mul_add, add_mul, mul_assoc, add_assoc]
    _ = (D * S + S * D) * T + P * T := by
      rw [hDP, zero_mul, zero_mul, add_zero, hc.eq, ← mul_assoc S D, ← add_mul, hPTS]
    _ = (D * S + S * D + P) * T := by simp only [add_mul]
    _ = T := by rw [hdec, one_mul]

end AdExactAbstract

#eval "CHECKPOINT: abstract ad_square_zero_exact_end completed"

set_option maxHeartbeats 2000000 in
/-- In dimension three every trace-zero cycle of the commutator is a boundary. -/
theorem ad_square_zero_exact (R X : Mat k 3) (hR : R*R=0) (hn : R ≠ 0)
    (ht : X.trace = 0) (hx : ad R X = 0) : ∃ Y : Mat k 3, ad R Y = X := by
  let e := (Matrix.toLinAlgEquiv' : Mat k 3 ≃ₐ[k] Module.End k (Fin 3 → k))
  have hs : e R * e R = 0 := by rw [← map_mul, hR, map_zero]
  have hD : e R ≠ 0 := by
    intro h
    apply hn
    exact e.injective (h.trans (map_zero e).symm)
  have hd : Module.finrank k (Fin 3 → k) = 3 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hXR : X * R = R * X := by
    ext i j
    have he := congrArg (fun M : Mat k 3 => M i j) hx
    change (R*X) i j + (X*R) i j = 0 at he
    exact (CharTwo.add_eq_zero.mp he).symm
  have hc : Commute (e X) (e R) := by
    change e X * e R = e R * e X
    calc
      _ = e (X * R) := (map_mul e X R).symm
      _ = e (R * X) := congrArg (fun M : Mat k 3 => e M) hXR
      _ = _ := map_mul e R X
  have ht' : LinearMap.trace k (Fin 3 → k) (e X) = 0 :=
    (Matrix.trace_toLin'_eq X).trans ht
  obtain ⟨Z, hZ⟩ := ad_square_zero_exact_end (e R) (e X) hs hD hd ht' hc
  refine ⟨e.symm Z, e.injective ?_⟩
  have hY : e (e.symm Z) = Z := e.apply_symm_apply Z
  rw [ad_apply, map_add, map_mul, map_mul, hY]
  exact hZ

#eval "CHECKPOINT before 3877: ad_square_zero_even"

theorem ad_square_zero_even (R : Mat k 3) (hR : R*R=0) (hn : R ≠ 0)
    (Q : EndMat k 3) (hQ : TraceProjector Q)
    (hc : ∀ X, Q (ad R X) = ad R (Q X)) : linRank Q % 2 = 0 := by
  unfold linRank
  apply even_rank_of_exact Q (ad R) hQ.idem hc
  · intro X
    rw [ad_sq,hR,ad_apply,zero_mul,mul_zero,add_zero]
  · intro X hx hd
    obtain ⟨Y,hY⟩ := hx
    have ht : X.trace = 0 := by rw [← hY]; exact hQ.trace_zero Y
    exact ad_square_zero_exact R X hR hn ht hd

#eval "CHECKPOINT before 3889: outer3_mul"

theorem outer3_mul (b a d c : Mid k) :
    outer3 b a * outer3 d c = pair a d • outer3 b c := by
  ext i j
  simp [outer3,pair,Matrix.mul_apply,Fin.sum_univ_succ,smul_eq_mul] <;> ring

#eval "CHECKPOINT before 3894: outer3_smul_right"

theorem outer3_smul_right (t : k) (b a : Mid k) :
    outer3 b (t • a) = t • outer3 b a := by
  ext i j
  simp [outer3,Pi.smul_apply,smul_eq_mul] <;> ring

#eval "CHECKPOINT before 3899: ad_smul_apply"

theorem ad_smul_apply (t : k) (R X : Mat k 3) :
    ad (t • R) X = t • ad R X := by
  ext i j
  simp [ad_apply,Matrix.mul_apply,Fin.sum_univ_succ,smul_eq_mul] <;> ring

#eval "CHECKPOINT before 3904: outer3_ne_zero"

theorem outer3_ne_zero (u v : Mid k) (hu : u ≠ 0) (hv : v ≠ 0) : outer3 u v ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, v j ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  intro h
  have he := congrArg (fun M : Mat k 3 => M i j) h
  exact mul_ne_zero hi hj he

#eval "CHECKPOINT before 3918: outer3_pair_square"

set_option maxHeartbeats 0 in
/-- Two rank-one projections whose pairing matrix has rank one give a
rank-one square-zero operator, without choosing a simultaneous normal form. -/
theorem outer3_pair_square (A C b d : Mid k)
    (hA : pair A b=1) (hC : pair C d=1) (hmn : pair A d * pair C b=1) :
    (outer3 b A + outer3 d C) * (outer3 b A + outer3 d C) =
      outer3 (pair A d • b+d) (pair C b • A+C) := by
  simp only [add_mul,mul_add,outer3_mul,hA,hC,one_smul]
  ext i j
  simp [outer3,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  first | linear_combination -(b i*A j)*hmn | linear_combination (b i*A j)*hmn

variable {G : Type*} [Group G]

#eval "CHECKPOINT before 3930: pair_reduction_even"

set_option maxHeartbeats 0 in
theorem pair_reduction_even (ρ : Rep k G 5) (B : BlockData ρ) (C : PairCase B)
    (F : EndMat k 5) (hF : TraceProjector F) (hEq : Equivariant ρ F) :
    linRank F % 2 = 0 := by
  let a := B.a C.g
  let b := B.b C.g
  let c := B.a C.h
  let d := B.b C.h
  let s := pair a b
  let t := pair c d
  have hs : s ≠ 0 := C.g_nonzero
  have ht : t ≠ 0 := C.h_nonzero
  let A := s⁻¹ • a
  let K := t⁻¹ • c
  have hA : pair A b = 1 := by
    change pair (s⁻¹ • a) b = 1
    rw [pair_smul_left]
    exact inv_mul_cancel₀ hs
  have hK : pair K d = 1 := by
    change pair (t⁻¹ • c) d = 1
    rw [pair_smul_left]
    exact inv_mul_cancel₀ ht
  let m := pair A d
  let n := pair K b
  have hmn : m*n=1 := by
    change pair (s⁻¹ • a) d * pair (t⁻¹ • c) b = 1
    rw [pair_smul_left,pair_smul_left]
    calc
      _ = s⁻¹*t⁻¹*(pair a d*pair c b) := by ring
      _ = s⁻¹*t⁻¹*(s*t) := by
        rw [← show s*t=pair a d*pair c b from C.pairing_rank_one]
      _ = (s⁻¹*s)*(t⁻¹*t) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hs,inv_mul_cancel₀ ht,one_mul]
  let u := m • b + d
  let v := n • A + K
  have hu : u ≠ 0 := by
    intro h
    apply C.b_independent (-m)
    funext i
    have he := congrFun h i
    change m*b i+d i=0 at he
    change d i=(-m)*b i
    linear_combination he
  have hv : v ≠ 0 := by
    intro h
    apply C.a_independent (-n*t*s⁻¹)
    funext i
    have he := congrFun h i
    change n*(s⁻¹*a i)+t⁻¹*c i=0 at he
    change c i=(-n*t*s⁻¹)*a i
    have he' := congrArg (fun x : k => t*x) he
    change t*(n*(s⁻¹*a i)+t⁻¹*c i)=t*0 at he'
    rw [mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ ht,one_mul,mul_zero] at he'
    linear_combination he'
  have huv : pair v u = 0 := by
    change pair (n • A+K) (m • b+d)=0
    rw [pair_add_left,pair_smul_left,pair_add_right,pair_add_right,pair_smul_right,pair_smul_right,hA,hK]
    change n*(m*1+m)+(m*n+1)=0
    rw [mul_one,CharTwo.add_self_eq_zero,mul_zero,hmn,CharTwo.add_self_eq_zero,zero_add]
  let R := outer3 u v
  have hr : R*R=0 := by
    change outer3 u v * outer3 u v = 0
    rw [outer3_mul,huv,zero_smul]
  have hRn : R ≠ 0 := outer3_ne_zero u v hu hv
  let P := outer3 b A
  let T := outer3 d K
  have hfactor : (P+T)*(P+T)=R := outer3_pair_square A K b d hA hK hmn
  let Q : EndMat k 3 := zModel.reduce F
  obtain ⟨hQ,hParity⟩ := zReduced_properties ρ B F hF hEq
  have hg (X : Mat k 3) : Q (ad P X)=ad P (Q X) := by
    change Q (ad (outer3 b (s⁻¹ • a)) X) = ad (outer3 b (s⁻¹ • a)) (Q X)
    simp only [outer3_smul_right,ad_smul_apply,map_smul]
    have he := reduced_commutes_outer ρ B C.g C.g_nonzero F hEq X
    change Q (ad (outer3 b a) X)=ad (outer3 b a) (Q X) at he
    rw [he]
  have hh (X : Mat k 3) : Q (ad T X)=ad T (Q X) := by
    change Q (ad (outer3 d (t⁻¹ • c)) X)=ad (outer3 d (t⁻¹ • c)) (Q X)
    simp only [outer3_smul_right,ad_smul_apply,map_smul]
    have he := reduced_commutes_outer ρ B C.h C.h_nonzero F hEq X
    change Q (ad (outer3 d c) X)=ad (outer3 d c) (Q X) at he
    rw [he]
  have hsum (X : Mat k 3) : Q (ad (P+T) X)=ad (P+T) (Q X) := by
    rw [ad_add_apply,map_add,hg,hh,← ad_add_apply]
  have hRC (X : Mat k 3) : Q (ad R X)=ad R (Q X) := by
    calc
      _ = Q (ad (P+T) (ad (P+T) X)) := by rw [ad_sq,hfactor]
      _ = ad (P+T) (Q (ad (P+T) X)) := hsum _
      _ = ad (P+T) (ad (P+T) (Q X)) := by rw [hsum]
      _ = _ := by rw [ad_sq,hfactor]
  exact hParity.trans (ad_square_zero_even R hr hRn Q hQ hRC)

#eval "CHECKPOINT before 4023: pair_reduction"

/-- Compatibility with the original statement: the stronger parity lemma
above avoids the simultaneous normal form. Once evenness is established,
the existential parity witness in the original statement can be zero. -/
theorem pair_reduction (ρ : Rep k G 5) (B : BlockData ρ) (C : PairCase B)
    (F : EndMat k 5) (hF : TraceProjector F) (hEq : Equivariant ρ F) :
    ∃ (a b : k) (Q : EndMat k 3),
      a ≠ 0 ∧ b ≠ 0 ∧ TraceProjector Q ∧
      (∀ X, Q (ad pg X) = ad pg (Q X)) ∧
      (∀ X, Q (ad (ph a b) X) = ad (ph a b) (Q X)) ∧
      linRank F % 2 = linRank Q % 2 := by
  refine ⟨1,1,0,one_ne_zero,one_ne_zero,?_,?_,?_,?_⟩
  · constructor <;> simp
  · intro X; simp
  · intro X; simp
  · rw [pair_reduction_even ρ B C F hF hEq]
    have hzero : (0 : EndMat k 3).range = ⊥ := LinearMap.range_eq_bot.mpr rfl
    rw [linRank,hzero,finrank_bot]

#eval "CHECKPOINT before 4039: weakBenson5_algClosed"

/-- Main theorem over an algebraically closed field. -/
theorem weakBenson5_algClosed [IsAlgClosed k] [Fintype G]
    (ρ : Rep k G 5) (hG : IsTwoGroup G) (hρ : Indecomp ρ) : WeakBenson ρ := by
  intro F hF hEq
  rcases central_reduction ρ hG hρ F hF hEq with h | h
  · exact h
  · obtain ⟨σ,B,P,hσ,hNo,hP,hEqP,hParity⟩ := h
    rw [hParity]
    rcases subgroup_selection σ hσ hNo B with hs | hp
    · exact even_of_fourSplit σ hG hs P hP hEqP
    · obtain ⟨C⟩ := hp
      exact pair_reduction_even σ B C P hP hEqP

#eval "CHECKPOINT before 4052: weakBenson5"

/-- Weak Benson in dimension five over any characteristic-two field. -/
theorem weakBenson5 [Fintype G]
    (ρ : Rep k G 5) (hG : IsTwoGroup G) (hρ : Indecomp ρ) : WeakBenson ρ := by
  apply descent_dim5 ρ hG hρ
  intro σ hσ
  exact weakBenson5_algClosed σ hG hσ

end PairFinish
end
end WeakBensonDim5

#eval "CHECKPOINT before 4062: #check WeakBensonDim5.weakBenson5"

#check WeakBensonDim5.weakBenson5
#eval "CHECKPOINT before 4063: #print axioms WeakBensonDim5.weakBenson5"

#print axioms WeakBensonDim5.weakBenson5
#eval "CHECKPOINT before 4064: #print axioms WeakBensonDim5.pair_reduction_even"

#print axioms WeakBensonDim5.pair_reduction_even
#eval "CHECKPOINT before 4065: #print WeakBensonDim5.WeakBenson"

#print WeakBensonDim5.WeakBenson

#eval "CHECKPOINT: ALL COMMANDS COMPLETED"
