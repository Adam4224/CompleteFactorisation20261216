module

public import BitYNumberQuota

@[expose] public section

noncomputable section
namespace BitYNumber
open BitXCode BitYFeasible BitYSeed
open BitPrivateNumberSchedule (baseBits baseRat high proposed step level width rational inverse)
open BitSeedSelection.IntegerSchedule (mainTime mainTop mainDegree mainHeight ceilSqrt)
open BitPrivateNumberSchedule (reserve interior)
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
variable {S : Type} {e : S → T} {w n k d j : S → ℕ}
open FifthPrintedRawQuota (repeats theta delta internalLoss sourceLoss)
open LateInternalCounterQuotas (rawHi rawLo algHi algLo)
open FifthPrintedStoppedSource (rawFromInverse)
open BitPrivateNumberSchedule (frame schedule)

section
structure FrameData (e : S → T) (w : S → ℕ) (r : S → BitPrivateInternalInput.Params) : Prop where
  fs : Num e w (fun s => (r s).fieldSize)
  wid : Num e w (fun s => (r s).width)
  rat : Num e w (fun s => (r s).rational)
  lo : Bounded e w (fun s => (r s).lower)
  up : Bounded e w (fun s => (r s).upper)
  cut : Bounded e w (fun s => (r s).cut)
  hi : Fast e w (fun s => T.bit (r s).high)
  room : Num e w (fun s => (r s).room)
  raw : Num e w (fun s => (r s).raw)
  alg : Num e w (fun s => (r s).algebraic)
  cand : Num e w (fun s => (r s).candidates)

def FrameTree (u : BitPrivateInternalInput.Params) :=
  T.pair (num u.fieldSize) (T.pair (num u.width) (T.pair (num u.rational) (T.pair (num u.lower) (T.pair (num u.upper) (T.pair (num u.cut) (T.pair (T.bit u.high) (T.pair (num u.room) (T.pair (num u.raw) (T.pair (num u.algebraic) (T.pair (num u.candidates) (T.nil)))))))))))

theorem Frame_repr (u : BitPrivateInternalInput.Params) : BitYSource.RFrame u (FrameTree u) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

variable {r : S → BitPrivateInternalInput.Params}
theorem FrameData.fast (h : FrameData e w r) : Fast e w (fun s => FrameTree (r s)) :=
  h.fs.fast.pair (h.wid.fast.pair (h.rat.fast.pair (h.lo.num.fast.pair (h.up.num.fast.pair (h.cut.num.fast.pair (h.hi.pair (h.room.fast.pair (h.raw.fast.pair (h.alg.fast.pair (h.cand.fast.pair (Fast.const .nil)))))))))))

theorem FrameData.size (h : FrameData e w r) :
    ∃ m : ℕ, ∀ s, BitYSource.FrameWidth (r s) ((w s+2)^m) := by
  obtain ⟨fs,wid,rat,lo,up,cut,hi,room,raw,alg,cand⟩ := h
  obtain ⟨m,h⟩ := (((((((((fs.width.max wid.width).max rat.width).max lo.small).max up.small).max cut.small).max room.width).max raw.width).max alg.width).max cand.width)
  refine ⟨m,fun s => ?_⟩
  have z := h s
  simp only [max_le_iff] at z
  exact ⟨z.1.1.1.1.1.1.1.1.1,z.1.1.1.1.1.1.1.1.2,z.1.1.1.1.1.1.1.2,z.1.1.1.1.1.1.2,z.1.1.1.1.1.2,z.1.1.1.1.2,z.1.1.2,z.1.2,z.2⟩

end
section
structure TopData (e : S → T) (w : S → ℕ) (r : S → BitPrivateTopInput.Params) : Prop where
  fs : Num e w (fun s => (r s).fieldSize)
  wid : Num e w (fun s => (r s).width)
  rat : Num e w (fun s => (r s).rational)
  base : Num e w (fun s => (r s).base)
  next : Num e w (fun s => (r s).target)
  raw : Num e w (fun s => (r s).raw)
  alg : Num e w (fun s => (r s).algebraic)
  cand : Num e w (fun s => (r s).candidates)

def TopTree (u : BitPrivateTopInput.Params) :=
  T.pair (num u.fieldSize) (T.pair (num u.width) (T.pair (num u.rational) (T.pair (num u.base) (T.pair (num u.target) (T.pair (num u.raw) (T.pair (num u.algebraic) (T.pair (num u.candidates) (T.nil))))))))

theorem Top_repr (u : BitPrivateTopInput.Params) : BitYSource.RTop u (TopTree u) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

variable {r : S → BitPrivateTopInput.Params}
theorem TopData.fast (h : TopData e w r) : Fast e w (fun s => TopTree (r s)) :=
  h.fs.fast.pair (h.wid.fast.pair (h.rat.fast.pair (h.base.fast.pair (h.next.fast.pair (h.raw.fast.pair (h.alg.fast.pair (h.cand.fast.pair (Fast.const .nil))))))))

theorem TopData.size (h : TopData e w r) :
    ∃ m : ℕ, ∀ s, BitYSource.TopWidth (r s) ((w s+2)^m) := by
  obtain ⟨fs,wid,rat,base,next,raw,alg,cand⟩ := h
  obtain ⟨m,h⟩ := (((((((fs.width.max wid.width).max rat.width).max base.width).max next.width).max raw.width).max alg.width).max cand.width)
  refine ⟨m,fun s => ?_⟩
  have z := h s
  simp only [max_le_iff] at z
  exact ⟨z.1.1.1.1.1.1.1,z.1.1.1.1.1.1.2,z.1.1.1.1.1.2,z.1.1.1.1.2,z.1.1.1.2,z.1.1.2,z.1.2,z.2⟩

end
end BitYNumber
#print axioms BitYNumber.FrameData.size
#print axioms BitYNumber.TopData.size
