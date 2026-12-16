module

public import BitYScalarApply
public import BitYScalarUniform

@[expose] public section

noncomputable section
namespace BitYLast.Backend
open BitXCode BitYCost BitYSeedBuild
open BitXCode (index)
open BitYSetup (get)
open BitYSparseCode (idx push)
open BitYPre (add_apply mul_apply)
open BitYBackend (Rate Cost Final)
open BitYScalar (priorCharge total scalarAllowance)
open LiteralSelectedRows (absolute)
open BitPrivateInitializedSlot (raw)
open Filter
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
variable {k N : ℕ} {ρ u t ids : T}

theorem absolute_values {raw : ℕ} {xs : List ℕ} (h : RL (RAbs raw) xs t) : RL RN xs t := by
  induction xs generalizing t with
  | nil => exact h
  | cons a xs ih =>
    obtain ⟨v,w,rfl,hv,hw⟩ := h
    exact ⟨_,_,rfl,hv.1,ih hw⟩

abbrev Eligible (k N : ℕ) := { z : Final k N // z.start.size ≤ N.size+3 }

theorem scalar_rate (late : 15 ≤ k) :
    Rate (X:=Eligible k) 0 (fun N x => scalarFactor x.val) := by
  have c := Rate.c (X:=Eligible k)
  have start : Rate (X:=Eligible k) 0 (fun N x => x.val.start.size) :=
    (Rate.bits.add (c 3)).mono (Eventually.of_forall fun N x => x.property)
  have f := BitYScalar.scalar_allowance_rate (X:=Eligible k) late (fun _ x => x.val) start
  have b := ((Final.price late).pull (Y:=Eligible k) (fun _ x => x.val)).size
  have a := ((c 15).left b).add (c 16)
  have d := ((b.left (((c 64).left b).add (c 60))).add ((c 1000).left b)).add (c 5000)
  exact ((a.add d).add f).add (c 250)

theorem scalar_bound (installed : ScalarInstalled) (late : 15 ≤ k) :
    ∃ b : ℕ → ℕ, Rate (X:=Record k) 0 (fun N _ => b N) ∧
      ∀ᶠ N : ℕ in atTop, ∀ (q : Record k N) (y : T) (z : Final k N),
      z.start=q.s → z.scalars=q.xs →
      ∀ ids, RL (RIndex z.call.archive) z.call.ids ids →
      ∀ a, (outcome z).1=.row a → ∀ u : T, RZ N a u.left →
      Eval runPublic (push ids remaining (frame q.stage y)) (.pair (.pair (.tag 1) u) (num (outcome z).2)) →
      ∀ t, RL (RAbs (raw k N)) (absolute z.call.archive z.call.ids) t →
        ∃ v, Within scalar (push t scalar (chosen z ids (frame q.stage y) (outcome z).2 u)) v
          (b N*(budget z+1)) := by
  obtain ⟨b,r,p⟩ := BitYScalar.uniform_rate (Y:=Record k) (scalar_rate late)
  refine ⟨b,r,?_⟩
  filter_upwards [p] with N each
  intro q y z start rows ids hi a hit u ha _ t ht
  have up := each ⟨z,by rw [start]; exact q.start_size⟩
  have arg := q.arguments y.left.left
  rw [←start,←rows] at arg
  obtain ⟨v,h⟩ := scalar_apply (ρ:=frame q.stage y) (u:=u) z hit ids hi ha
    ⟨rfl,rfl,arg.1,arg.2⟩ (absolute_values ht)
  rw [←show scalar=settlement from installed] at h
  exact ⟨v,h.mono (Nat.mul_le_mul_right _ up)⟩

end BitYLast.Backend
#print axioms BitYLast.Backend.scalar_rate
#print axioms BitYLast.Backend.scalar_bound
