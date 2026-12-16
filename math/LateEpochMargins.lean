module

public import LatePrivateQuota
public import PhysicalFiveScreenEpoch

@[expose] public section

/-! Astra 6.2. Each fixed limiting index has positive slack. The native
private array, the ordered pivot failure debit, and the marked sign give a
uniform-in-input constant on its eventually admitted rough inputs. -/
noncomputable section
namespace LateEpochMargins
open Filter Real IntegerInputScales FifthWindowCase
open LateAuxiliarySchedule (base reserve)
open FifthOwnRationalPopulation (timeTop)
open scoped Topology
def pre (k N : ℕ) := 1-(LatePrivateQuota.error k N+exp (-H N))
def post (N : ℕ) := (1-exp (-H N))*(105/128:ℝ)

private theorem expTail (a : ℝ) (hp : 0<a) :
    Tendsto (fun N=>exp (-(a*H N))) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (timeTop.const_mul_atTop hp))

theorem eventual (k : ℕ) : ∀ᶠ N : ℕ in atTop,
    0≤pre k N ∧ 0≤post N ∧ post N≤1 ∧ (1/4:ℝ)≤pre k N*post N/2 := by
  have bp : 0≤base k := by unfold LateAuxiliarySchedule.base; positivity
  have rp : 0<reserve k := by unfold LateAuxiliarySchedule.reserve LateAuxiliarySchedule.epsilon; positivity
  have a : 0<base k+3*reserve k/16 := by positivity
  have b : 0<5*reserve k/32 := by positivity
  have t : Tendsto (fun N : ℕ=>exp (-H N)) atTop (𝓝 0) := by simpa only [one_mul] using expTail 1 zero_lt_one
  have d : Tendsto (LatePrivateQuota.error k) atTop (𝓝 0) := by
    change Tendsto (fun N=>4*exp (-((base k+3*reserve k/16)*H N))+6*exp (-(5*reserve k/32)*H N)) atTop (𝓝 0)
    simpa only [neg_mul,mul_zero,zero_add] using ((expTail _ a).const_mul 4).add ((expTail _ b).const_mul 6)
  have p : Tendsto (pre k) atTop (𝓝 1) := by simpa only [pre,add_zero,sub_zero] using! (tendsto_const_nhds (x:=1)).sub (d.add t)
  have q : Tendsto post atTop (𝓝 (105/128:ℝ)) := by
    simpa only [post,sub_zero,one_mul] using! (((tendsto_const_nhds (x:=1)).sub t).mul_const (105/128))
  have joint:=((p.mul q).div_const 2).eventually (lt_mem_nhds (by norm_num : (1/4:ℝ)<1*(105/128)/2))
  filter_upwards [p.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1)),
    q.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<105/128)),
    q.eventually (gt_mem_nhds (by norm_num : (105/128:ℝ)<1)),joint]
    with N x y z h
  exact ⟨x.le,y.le,z.le,h.le⟩
end LateEpochMargins
set_option linter.hashCommand false in
#print axioms LateEpochMargins.eventual
