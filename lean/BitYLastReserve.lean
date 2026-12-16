module

public import BitYLastIterate
public import BitYLastUniform

@[expose] public section

/-! Each ordinary slot pays a bounded draw and polynomial control.
The reserves for exceptional work may have their own rate below the
dispatch ceiling. No independence assumption on suffixes is used. -/
namespace BitYLast.Private
open BitXCode BitYCost BitYResume BitYBackend Filter
open BitPrivateInitializedSlot (raw)
open BitYDispatch (ceiling)
open LateAuxiliarySchedule (base epsilon)
noncomputable section
set_option maxRecDepth 28000
set_option maxHeartbeats 5600000

variable {k : ℕ} {a : ℝ} {f p : Cost (Request k)}

theorem raw_fits (late : 15≤k) : 2*LateAuxiliarySchedule.base k < ceiling k := by
  have t := BitYLast.slack late
  have ep : 0 < epsilon k := by unfold epsilon; positivity
  unfold LateAuxiliarySchedule.charge at t
  linarith

theorem bill_rate (late : 15≤k) (ordinary : Rate 0 f) (reserve : Rate a p) :
    Rate (max (2*LateAuxiliarySchedule.base k) a) (fun N q=>bill q (f N q) (p N q)) := by
  have c := Rate.c (X:=Request k)
  have r := BitYLast.raw_rate (X:=Request k) late
  have w := BitYPrivate.raw_width_rate (X:=Request k) k
  have col := BitYPrivate.initialized_columns_size_rate (X:=Request k) late (fun _ q=>geometry q)
  have row := (c 38).left (BitYPrivate.caps_rows_width_rate k col)
  have t := r.right (((ordinary.add ((c 30).left w)).add row).add (c 1000))
  have s := (t.widen (le_max_left _ a)).add (reserve.widen (le_max_right _ _))
  exact (((s.add (row.widen s.sign)).add ((c 700).widen s.sign)).add
    (((c 15).left w).widen s.sign)).add ((c 450).widen s.sign)

def RootCosts (k : ℕ) :=
  ∃ f : Cost (Request k), Rate 0 f ∧ ∀ᶠ N : ℕ in atTop, ∀ q : Request k N, Roots q (f N q)

def ArithmeticCosts (k : ℕ) :=
  ∃ f g h p : Cost (Request k), Rate 0 f ∧ Rate 0 g ∧ Rate 0 h ∧ Rate 0 p ∧
    ∀ᶠ N : ℕ in atTop, ∀ q : Request k N, Four q (f N q) (g N q) (h N q) (p N q)

theorem root_costs (h : ArithmeticCosts k) : RootCosts k := by
  obtain ⟨f,g,h,p,a,b,c,d,u⟩ := h
  refine ⟨_,four_rate a b c d,?_⟩
  filter_upwards [u] with n t
  exact fun q => inside q (t q)

def ScreenCosts (k : ℕ) :=
  ∃ (a : ℝ) (f p : Cost (Request k)), a < ceiling k ∧ Rate 0 f ∧ Rate a p ∧
    ∀ᶠ N : ℕ in atTop, ∀ q : Request k N, OneStep q (f N q) (p N q)

theorem combined (late : 15≤k) (r : RootCosts k) (s : ScreenCosts k) : Prices k Price := by
  obtain ⟨g,rg,roots⟩ := r
  obtain ⟨a,f,p,lt,rf,rp,paid⟩ := s
  have rt := bill_rate late (rf.add (draw_rate k rg)) rp
  apply private_costs late
  · exact rectangles ⟨0,g,rp.sign.trans_lt lt,rg,roots⟩
  refine ⟨_,_,max_lt (raw_fits late) lt,rt,?_⟩
  filter_upwards [roots,paid] with N hr hp
  exact fun q => loop q (hr q) (hp q)

end
end BitYLast.Private
#print axioms BitYLast.Private.combined
