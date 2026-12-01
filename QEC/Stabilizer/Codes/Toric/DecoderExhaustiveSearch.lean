import Mathlib.Tactic
import QEC.Stabilizer.Codes.Toric.Decoder

/-!
# Reference minimum-weight decoder by exhaustive search

A non-algorithmic implementation of the decoder interface in
`Toric/Decoder.lean`: for each syndrome, choose (classically) a lightest
chain producing it. It exists to show that `MinWeightDecoder σ` and
`ToricMWPMDecoder L` are inhabited, so theorems quantified over decoders are
not vacuous. For a computable implementation see
`Toric/DecoderBruteForce.lean`.

## Main declarations

* `MinWeightDecoder.exists_minWeight_preimage`: every syndrome in the range
  of `σ` has a lightest preimage.
* `MinWeightDecoder.ofExhaustiveSearch`: the reference implementation.
* `ToricMWPMDecoder.ofExhaustiveSearch`: both toric sectors.
-/

namespace Quantum
namespace Stabilizer
namespace Lattice

namespace MinWeightDecoder

variable {L : ℕ} {S : Type*} [AddCommGroup S] [Module (ZMod 2) S]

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

namespace ToricMWPMDecoder

/-- Reference toric decoder built from `MinWeightDecoder.ofExhaustiveSearch`
in both sectors. -/
noncomputable def ofExhaustiveSearch (L : ℕ) [Fact (0 < L)] :
    ToricMWPMDecoder L :=
  ⟨.ofExhaustiveSearch _, .ofExhaustiveSearch _⟩

end ToricMWPMDecoder

end Lattice
end Stabilizer
end Quantum
