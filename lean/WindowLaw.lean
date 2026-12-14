module

public import WindowBridge
public import PlantSelection
public import Initialization
public import Separation
public import HeavyReturn

@[expose] public section

noncomputable section
namespace SpectralEdge.Plant
open MeasureTheory Filter Topology Finset Real Bernoulli Heavy SingularUpdate ModelMoment
open Bottom (pause finish)
variable {n : ℕ} {d D B K κ γ ε δ a α β b : ℝ} {z : ℂ}

set_option maxHeartbeats 900000

theorem heavy_window (hd : 1 < d) (hz : z ≠ 0) (hB : 0 < B) (hs : Spread.Sep z B) :
    Bottom.window z (mixture d) :=
  window_of_initialization hd hz hB hs (fun _ _ hγ he => Initialization.ready hd hz hγ he)

theorem small_log (hd : 1 < d) : ∀ᵐ z : ℂ ∂volume, SmallLog d z := by
  have hz : ∀ᵐ z : ℂ ∂volume, z ≠ 0 := by simp [ae_iff]
  filter_upwards [hz,Separation.square,Bottom.small hd] with z h₀ hsep himp
  obtain ⟨B,hB,hs⟩ := hsep
  exact himp (ESD.transfer_window (tv hd) (heavy_window hd h₀ hB hs))

end SpectralEdge.Plant
end
