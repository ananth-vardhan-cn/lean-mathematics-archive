import BarrierBasic

open Filter Finset Set
open scoped BigOperators Topology

namespace ExponentialBarrier
noncomputable section
namespace Quadrature

def h (x : ℝ) := 2 * (x * Real.log (x+1/2) - x * Real.log x)
def F (x : ℝ) := x*x*Real.log (x+1/2) - x*(x*Real.log x) + x/2 - Real.log (2*x+1)/4

theorem h_cont : ContinuousOn h (Set.Icc 0 1) := by
  have a : ContinuousOn (fun x : ℝ => Real.log (x+1/2)) (Set.Icc 0 1) :=
    (continuous_id.add continuous_const).continuousOn.log (by intro x hx; change x + 1 / 2 ≠ 0; linarith [hx.1])
  exact continuousOn_const.mul ((continuousOn_id.mul a).sub Real.continuous_mul_log.continuousOn)

theorem F_cont : ContinuousOn F (Set.Icc 0 1) := by
  have a : ContinuousOn (fun x : ℝ => Real.log (x+1/2)) (Set.Icc 0 1) :=
    (continuous_id.add continuous_const).continuousOn.log (by intro x hx; change x + 1 / 2 ≠ 0; linarith [hx.1])
  have b : ContinuousOn (fun x : ℝ => Real.log (2*x+1)) (Set.Icc 0 1) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn.log (by intro x hx; change 2*x+1 ≠ 0; linarith [hx.1])
  have c := (continuousOn_id.mul continuousOn_id).mul a
  have d := continuousOn_id.mul (Real.continuous_mul_log.continuousOn (s := Set.Icc (0 : ℝ) 1))
  exact ((c.sub d).add (continuousOn_id.div_const 2)).sub (b.div_const 4)

theorem F_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt F (h x) x := by
  have d := hasDerivAt_id x
  have a := (d.add_const (1/2 : ℝ)).log (by dsimp; linarith : id x + 1 / 2 ≠ 0)
  have b := ((d.const_mul 2).add_const 1).log (by dsimp; linarith : 2 * id x + 1 ≠ 0)
  have c := d.log (by simpa using ne_of_gt hx)
  convert (((((d.mul d).mul a).sub (d.mul (d.mul c))).add (d.div_const 2)).sub (b.div_const 4)) using 1
  dsimp [h]
  field_simp [ne_of_gt hx, show x + 1/2 ≠ 0 by linarith, show 2*x+1 ≠ 0 by linarith]
  ring

theorem h_log {x : ℝ} (hx : 0 < x) : h x = (2*x)*Real.log (1 + 1/(2*x)) := by
  rw [show 1 + 1/(2*x) = (x+1/2)/x by field_simp, Real.log_div (by linarith) (ne_of_gt hx)]
  unfold h
  ring

def mesh (n j : ℕ) := Real.sqrt j / Real.sqrt n

theorem mesh_sq {n : ℕ} (hn : 0<n) (j : ℕ) : mesh n j ^ 2 = (j : ℝ) / n := by
  rw [mesh, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

theorem mesh_nn (n j : ℕ) : 0 ≤ mesh n j := by unfold mesh; positivity

theorem mesh_next {n : ℕ} (hn : 0<n) (j : ℕ) : mesh n j < mesh n (j+1) := by
  apply (div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mpr
  exact (Real.sqrt_lt_sqrt_iff (by positivity)).mpr (by norm_num)

theorem mesh_mem {n j : ℕ} (hn : 0<n) (hj : j≤n) : mesh n j ∈ Set.Icc 0 1 := by
  refine ⟨mesh_nn _ _, ?_⟩
  exact (div_le_one (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mpr (Real.sqrt_le_sqrt (by exact_mod_cast hj))

theorem mesh_prod {n : ℕ} (hn : 0<n) (j : ℕ) :
    (mesh n (j+1) - mesh n j)*(mesh n (j+1)+mesh n j) = 1/(n:ℝ) := by
  have e := mesh_sq hn (j+1)
  rw [Nat.cast_add, Nat.cast_one, add_div] at e
  nlinarith [mesh_sq hn j]

theorem slope_mesh {n : ℕ} (hn : 0<n) (j : ℕ) :
    slope n j = 1 + (n:ℝ)*(mesh n (j+1) - mesh n j) := by
  have hr : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  unfold slope mesh
  field_simp [ne_of_gt hr]
  linear_combination (Real.sqrt (j+1 : ℕ) - Real.sqrt (j:ℝ)) * Real.sq_sqrt (show 0≤(n:ℝ) by positivity)

theorem cell {n : ℕ} (hn : 0<n) (j : ℕ) : cost (slope n j) / n =
    (mesh n (j+1) - mesh n j)*(1-h ((mesh n (j+1) + mesh n j)/2)) := by
  set a := mesh n j
  set b := mesh n (j+1)
  have hab : a < b := mesh_next hn j
  have ha : 0 ≤ a := mesh_nn _ _
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hprod : (b-a)*(b+a) = 1/(n:ℝ) := mesh_prod hn j
  have hunit : (b-a)*(b+a)*(n:ℝ) = 1 := (eq_div_iff (ne_of_gt hn')).mp hprod
  have hslope : slope n j = 1 + 1/(b+a) := by
    rw [slope_mesh hn]
    congr 1
    apply (eq_div_iff (by linarith : b+a ≠ 0)).mpr
    change n*(b-a)*(b+a)=1
    linarith [hunit]
  rw [h_log (by linarith : 0 < (b+a)/2), show 2*((b+a)/2) = b+a by ring, ← hslope]
  unfold cost
  rw [div_eq_iff (ne_of_gt hn')]
  have hs : slope n j - 1 = n*(b-a) := by rw [slope_mesh hn]; ring
  rw [hs]
  linear_combination Real.log (slope n j) * hunit

def primitive (x : ℝ) := x - F x

theorem cell_error {n j : ℕ} (hn : 0<n) (hj : j<n) {ε δ : ℝ} (hδ : 0<δ)
    (hmesh : 1/(n:ℝ) < δ^2)
    (hu : ∀ x ∈ Set.Icc 0 1, ∀ y ∈ Set.Icc 0 1, dist x y < δ → dist (h x) (h y) < ε) :
    |cost (slope n j)/n - (primitive (mesh n (j+1)) - primitive (mesh n j))| ≤
      (mesh n (j+1)-mesh n j)*ε := by
  set a := mesh n j
  set b := mesh n (j+1)
  have ha : a ∈ Set.Icc 0 1 := mesh_mem hn (by omega)
  have hb : b ∈ Set.Icc 0 1 := mesh_mem hn hj
  have hab : a < b := mesh_next hn j
  have hδ' : b-a < δ := by
    have hs : (b-a)*(b+a) = 1/(n:ℝ) := mesh_prod hn j
    have hsq : (b-a)^2 < δ^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) ha.1]
    by_contra! he
    nlinarith [mul_nonneg (by linarith : 0 ≤ b-a-δ) (by linarith : 0 ≤ b-a+δ)]
  obtain ⟨c,hc,hfc⟩ := exists_hasDerivAt_eq_slope F h hab
    (F_cont.mono (Set.Icc_subset_Icc ha.1 hb.2))
    (fun x hx => F_deriv (lt_of_le_of_lt ha.1 hx.1))
  have heq := (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hab))).mp hfc
  have cm : c ∈ Set.Icc 0 1 := ⟨by linarith [hc.1, ha.1], by linarith [hc.2, hb.2]⟩
  have mm : (b+a)/2 ∈ Set.Icc 0 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have hd : dist c ((b+a)/2) < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hc.1,hc.2]
  have hv := hu c cm ((b+a)/2) mm hd
  rw [Real.dist_eq] at hv
  rw [cell hn j]
  change |(b-a)*(1-h ((b+a)/2)) - (primitive b-primitive a)| ≤ (b-a)*ε
  rw [show (b-a)*(1-h ((b+a)/2)) - (primitive b-primitive a) =
       (b-a)*(h c-h ((b+a)/2)) by unfold primitive; linarith [heq]]
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hab.le)]
  exact mul_le_mul_of_nonneg_left hv.le (sub_nonneg.mpr hab.le)

theorem endpoints : primitive 1 - primitive 0 = (1/2:ℝ) - Real.log (3/2) + Real.log 3/4 := by
  norm_num [primitive,F]
  ring

theorem integral_evaluation :
    (∫ x : ℝ in 0..1, h x) = Real.log (3/2) + 1/2 - Real.log 3/4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one F_cont
    (fun x hx => F_deriv hx.1) (h_cont.intervalIntegrable_of_Icc zero_le_one)]
  norm_num [F]

end Quadrature
open Quadrature

theorem action_limit : Tendsto (fun n : ℕ => action n / n) atTop
    (𝓝 ((1/2:ℝ) - Real.log (3/2) + Real.log 3/4)) := by
  rw [← endpoints, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h_cont) (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ^2)
  refine ⟨N+1, ?_⟩
  intro n hn
  have hpos : 0<n := by omega
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hpos
  have hprec : 1/(n:ℝ) < δ^2 := by
    have hlt : 1/δ^2 < (n:ℝ) := hN.trans_le (by exact_mod_cast (show N ≤ n by omega))
    exact (div_lt_iff₀ hn').mpr (by linarith [(div_lt_iff₀ (show 0 < δ ^ 2 by positivity)).mp hlt])
  have mesh0 : mesh n 0 = 0 := by simp [mesh]
  have mesh1 : mesh n n = 1 := by rw [mesh,div_self]; positivity
  have total : (∑ j ∈ range n, (mesh n (j+1) - mesh n j)) = 1 := by
    rw [sum_range_sub, mesh0, mesh1]; ring
  have tel : (∑ j ∈ range n, (primitive (mesh n (j+1)) - primitive (mesh n j))) = primitive 1 - primitive 0 := by
    rw [sum_range_sub (fun j => primitive (mesh n j)), mesh1, mesh0]
  have ac : action n / n = ∑ j ∈ range n, cost (slope n j) / n := by
    rw [action, Fin.sum_univ_eq_sum_range (fun j => cost (slope n j)) n, Finset.sum_div]
  rw [Real.dist_eq, ac, ← tel, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range n, |cost (slope n j)/n - (primitive (mesh n (j+1)) - primitive (mesh n j))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range n, (mesh n (j+1)-mesh n j)*(ε/2) :=
      sum_le_sum (fun j hj => cell_error hpos (mem_range.mp hj) hδ hprec hu)
    _ = ε/2 := by rw [← Finset.sum_mul, total, one_mul]
    _ < ε := by linarith

#print axioms action_limit
end
end ExponentialBarrier
