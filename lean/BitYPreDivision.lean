module

public import BitYPreExactDivide
public import BitYProbeCountDivSmall

@[expose] public section

namespace BitYPre

open BitXCode BitYCost BitYFeasible

theorem dense_division_fast : DenseDivisionFast := by
  intro S e w n a b ctx p q
  obtain ⟨A,wa⟩ := p.cap
  obtain ⟨B,wb⟩ := q.cap
  obtain ⟨N,_,hn,en⟩ := ctx.num.fast
  obtain ⟨P,_,hp,ep⟩ := p.fast
  obtain ⟨Q,_,hq,eq⟩ := q.fast
  have fee := denseDivModPrice_small ctx.num.width (Small.const (max A B))
  refine ⟨.app (.app (.app denseDivModCode N) P) Q,_,((hn.add hp).add hq).add fee,?_⟩
  intro s ρ
  exact dense_divmod_counted (ctx.large s) (en s ρ) (ep s ρ) (eq s ρ)
    ((wa s).trans (le_max_left _ _)) ((wb s).trans (le_max_right _ _))

end BitYPre
