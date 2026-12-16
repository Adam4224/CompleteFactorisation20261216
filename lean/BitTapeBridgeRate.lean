module

public import BitTapeBridgePanel
public import BitYLastReserve

@[expose] public section

/-! Sum all overlap-free payments, taking one uniform envelope over
the possible archived successes of any given binary input. -/
noncomputable section
namespace BitTape.Bridge
open BitYBackend (Rate Cost Final)
open LateAuxiliarySchedule (base charge)
open BitYDispatch (ceiling)
open Filter
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1400000

def meter (k N W M : ℕ) := W+M+N.size+Supply.size k N
def bill (d : ℕ→ℕ→ℕ) (k N W M L K H J : ℕ) :=
  5*Supply.size k N + N.size + L + K + labelCost d k N (meter k N W M) L H + J + 100

abbrev Bounded (a : ℝ) (m : ℕ→ℕ) := Rate (X:=fun _=>Unit) a (fun N _=>m N)
variable {k : ℕ} {β : ℝ} {W M L K H : ℕ→ℕ} {d : ℕ→ℕ→ℕ} {t : Packing.Price}

theorem local_rate (late : 15 ≤ k) (w : Bounded 0 W) (m : Bounded 0 M) :
    Bounded 0 (fun N => meter k N (W N) (M N)) :=
  (((w.add m).add Rate.bits).add (Supply.size_rate late))

theorem cover (late : 15 ≤ k) (gap : β<ceiling k) (dc : Packing.Demand.Costs d) (tc : Packing.Costs (@t))
    (w : Bounded 0 W) (m : Bounded 0 M) (l : Bounded (2*base k) L)
    (fee : Bounded β K) (h : Bounded (base k+charge k) H) :
    ∃ (a : ℝ) (J : ℕ→ℕ), a<ceiling k ∧ 2*base k ≤ a ∧
      Bounded a (fun N => bill d k N (W N) (M N) (L N) (K N) (H N) (J N)) ∧
      ∀ᶠ N : ℕ in atTop, ∀ z : Final k N,
        Supply.tariff N z+t (meter k N (W N) (M N)) N z ≤ J N := by
  have budget := BitYLast.Private.raw_fits late
  have met := local_rate late w m
  have lev : Rate (2*base k)
      (fun N (z : Final k N)=>Supply.tariff N z+t (meter k N (W N) (M N)) N z) :=
    ((Supply.rate late).widen l.sign).add (tc late (met.pull (Y:=Final k) (fun _ _=>())))
  obtain ⟨b,J,bg,pay,all⟩ := BitYLast.envelope (Y:=fun _=>Unit) budget lev
  let a := max (max (2*base k) β) (max (base k+charge k) b)
  have first : 2*base k ≤ a := (le_max_left _ _).trans (le_max_left _ _)
  have second : β ≤ a := (le_max_right _ _).trans (le_max_left _ _)
  have third : base k+charge k ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have last : b ≤ a := (le_max_right _ _).trans (le_max_right _ _)
  have zero := l.sign.trans first
  have c (n : ℕ) := (Rate.c (X:=fun _=>Unit) n).widen zero
  have labels := ((((Base.price_rate late).widen zero).add (c 1)).add
    ((dc met l).widen first)).add (c 1)
  have warm := (((Rate.c (X:=fun _=>Unit) 5).left (Supply.size_rate late)).add Rate.bits).widen zero
  refine ⟨a,J,max_lt (max_lt budget gap) (max_lt (BitYLast.slack late) bg),first,?_,all⟩
  exact (((((warm.add (l.widen first)).add (fee.widen second)).add
    (labels.add (h.widen third))).add (pay.widen last)).add (c 100))

end BitTape.Bridge
#print axioms BitTape.Bridge.cover
