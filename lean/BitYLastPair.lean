module

public import BitYLastRowSource

@[expose] public section

/-! The public evaluator supplies the numerical meter. Obtain its
bound and a concrete residue before charging the scalar fold. -/
namespace BitYLast
open BitXCode BitYCost BitYSeedBuild BitYSparseCode
open BitXCode (index)
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 9500000

namespace Backend
open BitYPublic (RRows)
open BitYFlag (Response RPivots)
open BitYBackend (Rate Cost Final)
open BitPrivateInitializedSlot (raw)
open BitPublicPaidTerminal (numericalRows)

variable {k N : ℕ}

open BitYPre (add_apply mul_apply)
open BitYSetup (get)
open LiteralSelectedRows (absolute)


open BitYFlag (ROutcome)
open MainInternalChildLoop (Outcome)

variable (z : Final k N) {s : Stage k N} {ids y : T}

def PairCost (ρ : T) (limit : ℕ) :=
  ∀ ids, RL (RIndex z.call.archive) z.call.ids ids →
    (∃ tag u w, Within runPublic (push ids remaining ρ) (.pair (.pair tag u) w) limit) ∧
    (∀ a, (outcome z).1=.row a → ∀ u : T, RZ N a u.left →
      Eval runPublic (push ids remaining ρ) (.pair (.pair (.tag 1) u) (num (outcome z).2)) →
      ∀ t, RL (RAbs (raw k N)) (absolute z.call.archive z.call.ids) t →
        ∃ v, Within scalar (push t scalar (chosen z ids ρ (outcome z).2 u)) v limit)

theorem jobs_of_pair {limit : ℕ}
    (r : Response N N.size (source s.v) y)
    (reached : ∃ t, source s.v=some (.row (z.call.F,z.call.archive.pivotRows,z.call.payload),t))
    (from_log : let _ := s.v.nz; z.call.archive.privateRows=numericalRows k N s.v.log)
    (h : PairCost z (frame s y) limit) : Jobs z (frame s y) limit := by
  intro ids hi
  obtain ⟨⟨tag,u,w,paid⟩,last⟩ := h ids hi
  obtain ⟨_,e,v,w',rfl,hv,hw⟩ := rows_semantics z r reached from_log hi
  have same := BitYProbeCount.evaluation_unique paid.value e
  cases same
  change w=num (outcome z).2 at hw
  subst w
  have le := bound_outcome z
  cases eq : (outcome z).1 with
  | failed =>
    rw [eq] at hv
    have empty : tag=.tag 0 := hv.1
    subst tag
    exact ⟨0,u,_,by decide,le,paid,fun h=>by contradiction⟩
  | factor d good =>
    rw [eq] at hv
    have factor : tag=.tag 2 := hv.1
    subst tag
    exact ⟨2,u,_,by decide,le,paid,fun h=>by contradiction⟩
  | row a =>
    rw [eq] at hv
    have row : tag=.tag 1 := hv.1
    subst tag
    exact ⟨1,u,_,by decide,le,paid,fun _=>last a eq u hv.2.1 paid.value⟩

end Backend
end
end BitYLast
#print axioms BitYLast.Backend.jobs_of_pair
