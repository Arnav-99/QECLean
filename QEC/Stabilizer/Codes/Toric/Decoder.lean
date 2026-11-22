import Mathlib.Tactic
import QEC.Stabilizer.Codes.Toric.LogicalCorrespondenceX
import QEC.Stabilizer.Codes.Toric.LogicalCorrespondenceZ

/-!
# Minimum-weight decoders for the toric code

An *interface* for minimum-weight (MWPM-style) decoders of the `L × L` toric
code, kept separate from any implementation. Results about decoders should
take a `ToricMWPMDecoder L` (or a `MinWeightDecoder σ`) as an argument and use
only the fields and theorems in this file, so they hold for every
implementation.

## Design

* **Chain level, one sector at a time.** The toric code is CSS: an X error on
  edge set `c` is detected only by the Z-type vertex checks, through
  `xSyndrome L c = ∂₁ c`, and a Z error only by the X-type face checks,
  through `zSyndrome L c = toricDualBoundary L c`. MWPM decodes the two
  sectors independently, so the interface is a pair of single-sector
  decoders. `MinWeightDecoder σ` is generic in the syndrome map `σ`; the two
  toric sectors are its two instances.
* **The decoder sees only the syndrome.** `decode : S → C1 L` takes a
  syndrome, not an error, so it cannot cheat by reading the error. The
  correction for error `e` is `decode (σ e)`.
* **Two fields; everything else is derived.**
  - `syndrome_decode` says the correction reproduces the observed syndrome.
  - `weight_le` says the correction weighs no more than *any* error with
    that syndrome. This is minimality, which is what an exact MWPM decoder
    guarantees on the toric code.

  The residual error `e + correction e` having trivial syndrome is a theorem
  (`syndrome_residual`), not a field. It follows from `syndrome_decode` by
  linearity of `σ` over `ZMod 2`.
* **Structure, not class.** There are many implementations and none is
  canonical, so typeclass resolution has nothing sensible to pick.
  Downstream results take `(D : ToricMWPMDecoder L)` explicitly.

The weight bound is per sector. For a general Pauli error `X(eₓ) Z(e_z)`,
the combined correction can weigh more than the error. For example, a
Y-heavy error has Pauli weight `|eₓ ∪ e_z|`, but the two corrections can
land on disjoint edges.

`MinWeightDecoder.ofExhaustiveSearch` is a non-algorithmic reference
implementation (pick a lightest chain with the right syndrome). It shows the
interface is satisfiable, so results proved against it are not vacuous.

## Main declarations

* `xSyndrome`, `zSyndrome`: the two toric syndrome maps.
* `MinWeightDecoder σ`: single-sector decoder interface.
* `MinWeightDecoder.syndrome_residual`: corrected error has zero syndrome.
* `MinWeightDecoder.correction_eq_zero_of_syndrome_eq_zero`: trivial
  syndrome gives the trivial correction.
* `ToricMWPMDecoder L`: the X-sector and Z-sector decoders bundled.
* `ToricMWPMDecoder.xResidual_commutesWithZChecks` /
  `zResidual_commutesWithXChecks`: the corrected Pauli operator commutes with
  every stabilizer check of the opposite type.
-/

namespace Quantum
namespace Stabilizer
namespace Lattice

open scoped ToricChain

/-! ## Syndrome maps -/

section Syndromes

variable (L : ℕ) [Fact (0 < L)]

/-- Syndrome of an X error on edge set `c`: the vertex checks it trips.
Bit `v` is `∂₁ c v`, the parity of `c` on the four edges at `v`. -/
abbrev xSyndrome : C1 L →ₗ[ZMod 2] C0 L := ∂₁ (L := L)

/-- Syndrome of a Z error on edge set `c`: the face checks it trips.
Bit `f` is `toricDualBoundary L c f`, the parity of `c` on the four edges of
`f`. -/
abbrev zSyndrome : C1 L →ₗ[ZMod 2] C2 L := toricDualBoundary L

end Syndromes

/-! ## Single-sector decoder interface -/

/-- A minimum-weight decoder for one error sector with syndrome map `σ`.

`decode` maps an observed syndrome to a correction chain. The two fields
say that the correction explains the syndrome, and that it weighs no more
than any error producing that syndrome. On syndromes outside the range of
`σ`, `decode` is unconstrained. -/
structure MinWeightDecoder {L : ℕ} {S : Type*} [AddCommGroup S]
    [Module (ZMod 2) S] (σ : C1 L →ₗ[ZMod 2] S) where
  /-- Decoding map: observed syndrome to correction chain. -/
  decode : S → C1 L
  /-- The correction reproduces the syndrome of the error. -/
  syndrome_decode : ∀ e : C1 L, σ (decode (σ e)) = σ e
  /-- Minimality: the correction is no heavier than the error. Since `decode`
  sees only `σ e`, this bounds it by every error with the same syndrome; see
  `MinWeightDecoder.weight_correction_le_of_syndrome_eq`. -/
  weight_le : ∀ e : C1 L, edgeWeight (decode (σ e)) ≤ edgeWeight e

namespace MinWeightDecoder

variable {L : ℕ} {S : Type*} [AddCommGroup S] [Module (ZMod 2) S]
  {σ : C1 L →ₗ[ZMod 2] S} (D : MinWeightDecoder σ)

/-- The correction the decoder applies to error `e`. -/
def correction (e : C1 L) : C1 L := D.decode (σ e)

/-- The error left after applying the correction (chain addition is Pauli
multiplication, see `toricXOperatorOfChain_add`). -/
def residual (e : C1 L) : C1 L := e + D.correction e

/-- The correction has the same syndrome as the error. -/
theorem syndrome_correction (e : C1 L) : σ (D.correction e) = σ e :=
  D.syndrome_decode e

/-- The correction is no heavier than the error. -/
theorem weight_correction_le (e : C1 L) :
    edgeWeight (D.correction e) ≤ edgeWeight e :=
  D.weight_le e

/-- The correction depends on the error only through its syndrome. -/
theorem correction_eq_of_syndrome_eq {e e' : C1 L} (h : σ e = σ e') :
    D.correction e = D.correction e' := by
  simp [correction, h]

/-- Minimality against every explanation: the correction is no heavier than
any chain with the same syndrome as the error. -/
theorem weight_correction_le_of_syndrome_eq {e e' : C1 L} (h : σ e' = σ e) :
    edgeWeight (D.correction e) ≤ edgeWeight e' := by
  rw [← D.correction_eq_of_syndrome_eq h]
  exact D.weight_correction_le e'

/-- In a `ZMod 2`-module every element is its own inverse. -/
lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (x : M) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- The residual error has trivial syndrome: error plus correction trips no
check. -/
theorem syndrome_residual (e : C1 L) : σ (D.residual e) = 0 := by
  rw [residual, map_add, syndrome_correction]
  exact zmod2_add_self _

/-- The residual error lies in the kernel of the syndrome map. -/
theorem residual_mem_ker (e : C1 L) : D.residual e ∈ LinearMap.ker σ :=
  LinearMap.mem_ker.mpr (D.syndrome_residual e)

/-- A chain of weight zero is the zero chain. -/
lemma eq_zero_of_edgeWeight_eq_zero {c : C1 L} (h : edgeWeight c = 0) :
    c = 0 := by
  have hs : edgeSupport c = ∅ := Finset.card_eq_zero.mp h
  funext f
  by_contra hne
  have hf : f ∈ edgeSupport c := (mem_edgeSupport c f).mpr hne
  simp [hs] at hf

/-- No syndrome, no correction: if the error trips no check, the decoder
applies the identity. -/
theorem correction_eq_zero_of_syndrome_eq_zero {e : C1 L} (h : σ e = 0) :
    D.correction e = 0 := by
  have hle := D.weight_correction_le_of_syndrome_eq (e := e) (e' := 0) (by simp [h])
  have h0 : edgeWeight (0 : C1 L) = 0 := by simp [edgeWeight, edgeSupport]
  exact eq_zero_of_edgeWeight_eq_zero (by omega)

/-! ### Reference implementation -/

/-- Every syndrome in the range of `σ` has a lightest preimage. -/
lemma exists_minWeight_preimage (σ : C1 L →ₗ[ZMod 2] S) {s : S}
    (h : ∃ c, σ c = s) :
    ∃ c, σ c = s ∧ ∀ c', σ c' = s → edgeWeight c ≤ edgeWeight c' := by
  classical
  have hP : ∃ n, ∃ c, σ c = s ∧ edgeWeight c = n :=
    let ⟨c, hc⟩ := h
    ⟨_, c, hc, rfl⟩
  obtain ⟨c, hc, hw⟩ := Nat.find_spec hP
  exact ⟨c, hc, fun c' hc' => hw ▸ Nat.find_min' hP ⟨c', hc', rfl⟩⟩

open Classical in
/-- Reference implementation by exhaustive search: return a lightest chain
with the observed syndrome (and `0` off the range of `σ`). Not an algorithm,
just a witness that `MinWeightDecoder σ` is inhabited. -/
noncomputable def ofExhaustiveSearch (σ : C1 L →ₗ[ZMod 2] S) :
    MinWeightDecoder σ where
  decode s :=
    if h : ∃ c, σ c = s then Classical.choose (exists_minWeight_preimage σ h)
    else 0
  syndrome_decode e := by
    have h : ∃ c, σ c = σ e := ⟨e, rfl⟩
    rw [dif_pos h]
    exact (Classical.choose_spec (exists_minWeight_preimage σ h)).1
  weight_le e := by
    have h : ∃ c, σ c = σ e := ⟨e, rfl⟩
    rw [dif_pos h]
    exact (Classical.choose_spec (exists_minWeight_preimage σ h)).2 e rfl

instance (σ : C1 L →ₗ[ZMod 2] S) : Nonempty (MinWeightDecoder σ) :=
  ⟨ofExhaustiveSearch σ⟩

end MinWeightDecoder

/-! ## Toric MWPM decoder interface -/

/-- A minimum-weight decoder for the `L × L` toric code: an X-sector decoder
reading vertex syndromes and a Z-sector decoder reading face syndromes. An
error `X(eₓ) Z(e_z)` gets the correction
`X(xDecoder.correction eₓ) Z(zDecoder.correction e_z)`. -/
structure ToricMWPMDecoder (L : ℕ) [Fact (0 < L)] where
  /-- Decodes X errors from the vertex (Z-check) syndrome. -/
  xDecoder : MinWeightDecoder (xSyndrome L)
  /-- Decodes Z errors from the face (X-check) syndrome. -/
  zDecoder : MinWeightDecoder (zSyndrome L)

namespace ToricMWPMDecoder

/-- Reference toric decoder built from `MinWeightDecoder.ofExhaustiveSearch`
in both sectors. -/
noncomputable def ofExhaustiveSearch (L : ℕ) [Fact (0 < L)] :
    ToricMWPMDecoder L :=
  ⟨.ofExhaustiveSearch _, .ofExhaustiveSearch _⟩

variable {L : ℕ} [Fact (2 ≤ L)] (D : ToricMWPMDecoder L)

open StabilizerGroup.ToricCodeN in
/-- Per-check syndrome agreement, X sector, at the operator level: each
vertex check anticommutes with the X correction exactly when it anticommutes
with the X error. -/
theorem xCorrection_vertexStab_commutes_iff (e : C1 L) (x y : Fin L) :
    (vertexStab L x y * toricXOperatorOfChain L (D.xDecoder.correction e) =
        toricXOperatorOfChain L (D.xDecoder.correction e) * vertexStab L x y) ↔
      (vertexStab L x y * toricXOperatorOfChain L e =
        toricXOperatorOfChain L e * vertexStab L x y) := by
  rw [vertexCheckCommutes_iff_boundary1_zero_at,
    vertexCheckCommutes_iff_boundary1_zero_at,
    show ∂₁ (L := L) (D.xDecoder.correction e) = ∂₁ (L := L) e from
      D.xDecoder.syndrome_correction e]

open StabilizerGroup.ToricCodeN in
/-- Per-check syndrome agreement, Z sector, at the operator level: each face
check anticommutes with the Z correction exactly when it anticommutes with
the Z error. -/
theorem zCorrection_faceStab_commutes_iff (e : C1 L) (x y : Fin L) :
    (faceStab L x y * toricZOperatorOfChain L (D.zDecoder.correction e) =
        toricZOperatorOfChain L (D.zDecoder.correction e) * faceStab L x y) ↔
      (faceStab L x y * toricZOperatorOfChain L e =
        toricZOperatorOfChain L e * faceStab L x y) := by
  rw [faceCheckCommutes_iff_dualBoundaryAt, faceCheckCommutes_iff_dualBoundaryAt,
    show toricDualBoundary L (D.zDecoder.correction e) = toricDualBoundary L e from
      D.zDecoder.syndrome_correction e]

/-- The corrected X error, as a Pauli operator, is error times correction. -/
theorem toricXOperatorOfChain_xResidual (e : C1 L) :
    toricXOperatorOfChain L (D.xDecoder.residual e) =
      toricXOperatorOfChain L e *
        toricXOperatorOfChain L (D.xDecoder.correction e) :=
  toricXOperatorOfChain_add L _ _

/-- The corrected Z error, as a Pauli operator, is error times correction. -/
theorem toricZOperatorOfChain_zResidual (e : C1 L) :
    toricZOperatorOfChain L (D.zDecoder.residual e) =
      toricZOperatorOfChain L e *
        toricZOperatorOfChain L (D.zDecoder.correction e) :=
  toricZOperatorOfChain_add L _ _

/-- The corrected X error is a 1-cycle. -/
theorem xResidual_mem_toricCycles (e : C1 L) :
    D.xDecoder.residual e ∈ Z₁ L :=
  D.xDecoder.residual_mem_ker e

/-- The corrected Z error is a dual 1-cycle. -/
theorem zResidual_mem_toricDualCycles (e : C1 L) :
    D.zDecoder.residual e ∈ Z¹ L :=
  D.zDecoder.residual_mem_ker e

/-- After X correction, the residual operator commutes with every vertex
(Z-type) check: the corrected state has trivial syndrome. -/
theorem xResidual_commutesWithZChecks (e : C1 L) :
    xCommutesWithZChecks L (D.xDecoder.residual e) :=
  (xCommutesWithZChecks_iff_mem_toricCycles L _).mpr
    (D.xResidual_mem_toricCycles e)

/-- After Z correction, the residual operator commutes with every face
(X-type) check: the corrected state has trivial syndrome. -/
theorem zResidual_commutesWithXChecks (e : C1 L) :
    zCommutesWithXChecks L (D.zDecoder.residual e) :=
  (zCommutesWithXChecks_iff_mem_toricDualCycles L _).mpr
    (D.zResidual_mem_toricDualCycles e)

end ToricMWPMDecoder

end Lattice
end Stabilizer
end Quantum
