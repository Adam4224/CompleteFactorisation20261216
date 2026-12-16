module

public import BitYFixedCall

@[expose] public section

/-! A uniform bound on finalizing a packet, including all base work.
Its exponent is independent of the random tape and accepted ranks. -/
namespace BitYBaseCalls
open BitXCode BitYCost BitYSeedBuild BitYSparseCode BitYFeasible
open BitOrderedBaseSeed (digits correction)
open BitYSetup.Field (baseForm)
noncomputable section
set_option maxRecDepth 26000
set_option maxHeartbeats 5800000

open BitYSetup (get)
open BitYSetup.Field (headValue Strong OutcomeR Record)

def weight (s : Record) := s.N.size+s.n+s.M.size+s.σ.size

theorem total (p : ℕ) :
    Small weight (fun s => (weight s+1+initCost s.N s.n s.q s.r+
      (fee s.N s.n s.q s.r+60)+2)^p) := by
  have a : Small weight (fun s => s.N.size) := Small.scale.mono (by intro s; unfold weight; omega)
  have n : Small weight Record.n := Small.scale.mono (by intro s; unfold weight; omega)
  have m : Small weight (fun s => s.M.size) := Small.scale.mono (by intro s; unfold weight; omega)
  have q : Small weight (fun s => s.q.size) := m.mono (fun s => Nat.size_le_size s.prime)
  have r : Small weight (fun s => s.r.size) := m.mono (fun s => Nat.size_le_size s.offset)
  obtain ⟨c,e⟩ := polynomial (N:=Record.N) (q:=Record.q) (r:=Record.r) a n q r
  have start : Small weight (fun s => initCost s.N s.n s.q s.r) :=
    ((c.add e).add (.const 150)).mono (by intro s; unfold initCost cCharge eCharge; omega)
  have d := n.add (.const 2)
  have span := (((((q.add r).add d).add a).add d).add (.const 2))
  have z := span.pow (Classical.choose BitYDigit.widths.width)
  have work := (c.add ((Small.const 2).mul e)).add ((Small.const 1000).mul
    ((((q.add r).add z).add n).add (.const 3)))
  exact ((((Small.scale.add (.const 1)).add start).add (work.add (.const 60))).add (.const 2)).pow p

theorem installed :
    ∃ power : ℕ, ∀ {N M n Q r σ : ℕ} [NeZero N]
      {xs : List (Option ℤ)} {x γ ρ : T} {a b c d e f : T} {i j k l p q : ℕ}
      {input w t : List Bool} {test : ℕ → Bool},
    BitNumericalRationalSetup.run N M (N.size^3) (N.size^2) test input = some (.row (Q,r),w) →
    RoughDyadicCoefficientCursor.run σ N.size (n+2) w = some (xs,t) →
    Within a ρ (num N) i → Within b ρ (num n) j → Within c ρ .nil k →
    Within d ρ (.pair (.lam initBody) γ) l → Within e ρ (headValue Q r) p → Within f ρ (BitYSetup.Field.Guard.tree xs) q →
    Coefficients N n x → get γ 1=x → get γ 4=num n →
    ∃ y, Within (.app (.app (.app (.app (.app (.app (BitYSetup.Field.finish BitYSetup.Field.Guard.program) a) b) c) d) e) f) ρ y
      (i+j+k+l+p+q+(N.size+n+M.size+σ.size+2)^power) ∧
      OutcomeR N (Strong n) (BitNumericalFieldSetup.finish (N:=N) (baseForm N n) (.row (Q,r)) xs) y := by
  obtain ⟨p,run⟩ := BitYSetup.Field.packet
  obtain ⟨k,le⟩ := total p
  refine ⟨k,?_⟩
  intro N M n Q r σ inst xs x γ ρ a b c d e f i j k l m u input w t test
    ok tape hN hn hi hb hh hx seed h₁ h₄
  obtain ⟨qle,rle⟩ := BitYSetup.Field.ranks ok
  obtain ⟨v,δ,η,ν,left,right⟩ := init_counted seed h₁ h₄ Q r
  obtain ⟨y,step,rel⟩ := run ok tape hN hn hi hb hh hx
    (init_realizes seed h₁ h₄) left right (fixed N n Q r δ η ν _)
  exact ⟨y,step.mono (Nat.add_le_add_left (le ⟨N,n,M,σ,Q,r,0,0,0,qle,rle⟩) _),rel⟩

end
end BitYBaseCalls
#print axioms BitYBaseCalls.installed
