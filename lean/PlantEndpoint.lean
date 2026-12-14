module

public import PlantCharge

/-! # Endpoint product bounds and the cost of one short epoch -/

@[expose] public section

namespace SpectralEdge.Plant.Plan
open MeasureTheory Finset Filter Topology Matrix SingularUpdate Bernoulli
noncomputable section

variable {B K ε : ℝ}

/-- The cost bound holds for every subset of the prescribed width,
not only the worst subset in singular-value order. -/
theorem endpoint (hB : 1 ≤ B) (hk : 0 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Plan n) (x : Grid n) (w : ℕ),
      P.H = Bottom.finish n → P.m+(P.N+P.H)=n → P.b = threshold n P.N K →
      0<w → n ≤ 4*(P.m-P.r-w) → (P.N:ℝ) ≤ ε^2*n →
      (∑ i, energy (P.full x i)) ≤ B*n → 0 < active (P.M x 0) w P.r →
      cost (P.M x 0) w P.r ≤ ε*n → P.Spread x → P.height (P.N+P.H) x = 0 →
      ∀ J : Finset (Fin n), J.card=w →
        ∑ i ∈ J, -Real.log (Hermitization.singular (P.full x) i) ≤
          (3 + overhead B ε + 16*K)*ε*n := by
  filter_upwards [charged_limit (overhead_nonneg hB hε) (show 0 ≤ 2*K by positivity)
    (overhead B ε + 2*K) hε hε',eventually_ge_atTop 1] with n he hn
  intro P x w hH hsum hb hw hroom hN hF hstart hcost hs hz J hJ
  have path := P.charged x hB hk hε hsum hb hw hroom hn hF hs hstart
  have hr := P.charge_budget x hB hε hsum hF
  have ht := P.M_terminal x hsum
  rw [← hH] at he
  have h := he hsum ht hN path hcost hr hz J hJ
  simp only [square_submatrix] at h
  rwa [show 16*K = 8*(2*K) by ring]

theorem overhead_small (hB : 1 ≤ B) (K : ℝ) :
    Tendsto (fun ε : ℝ => (3 + overhead B ε + 16*K)*ε) (𝓝[>] 0) (𝓝 0) := by
  have hb : 0 < B := by linarith
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one,mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have hc : Tendsto (fun ε : ℝ => Real.log (1000000 * (B + 4*B*ε)))
      (𝓝[>] 0) (𝓝 (Real.log (1000000 * (B + 4*B*0)))) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hid)))).log
      (by positivity)
  have h := ((((tendsto_const_nhds (x := (3:ℝ))).add hc).add (tendsto_const_nhds (x := 16*K))).mul hid).sub hlog
  rw [mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  unfold overhead
  rw [show 1000000 * (B / ε + 4 * B) = (1000000 * (B + 4 * B * ε)) / ε by
    field_simp,Real.log_div (by positivity) hp.ne']
  ring

end
end SpectralEdge.Plant.Plan
