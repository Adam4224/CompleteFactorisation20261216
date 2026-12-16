module

public import BitTapeSupplyWord
public import BitTapeProbeCacheFlag
public import BitTapePackOnce
public import BitTapeRationalPrepareRate
public import BitYPublicPlanRate
public import BitYPrivateInitRate
public import BitYFlagMarkTree

@[expose] public section

/-! A single resident packet suffices for all six auxiliary ports.
The final call is a specification of the desired output only. -/
noncomputable section
namespace BitTape.Supply
open BitXCode (T num integer)
open BitYCost (Within Call)
open BitYFeasible (Small Fast Num)
open BitYBackend (Rate Cost)
open BitTape.TreeIO (width tape)
open Packing (L)
open Packing.Walk (cells glyph)
open NativeMixedLedger (Family FieldSlot slotID)
open LiteralPhysicalFieldData (low)
open BitYReconstruct (proposalTree proposalFee)
open Order.Stream (word record)
open BitYMetadata (Signed)
set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 120000


open BitYBackend (Final)
open Probe.Cache (flagCode flagTime flagPrice validPrice objectCode allowance metaFn)
open BitYPublic.Plan (rawCost raw_rate)
open BitPrivateInitializedSlot (raw)
open BitYSetup (σ)
open Opening (limit)
open Filter
open Packing (Emits)
open BitTape.Packing
open BitTape.Compact (bin)
variable {k N M : ℕ}

def basis (k N : ℕ) :=
  k + N.size + flagTime k N + flagPrice k N + allowance k N (limit k N) +
  validPrice k N + rawCost k N

theorem basis_rate {X : ℕ→Type} (late : 15≤k) : Rate (X:=X) 0 (fun N _=>basis k N) :=
  ((((((Rate.c k).add Rate.bits).add (Probe.Cache.flag_time late)).add
    (Probe.Cache.flag_price late)).add (Probe.Cache.allowance_rate late)).add
    (Probe.Cache.valid_price late)).add (raw_rate k)

structure Job where
  k : ℕ
  N : ℕ
  z : Final k N
  u : List Bool
  b : T
  y : T
  g : T
  f : T
  big : 1<N
  deg : ∀ i,z.call.F.level i ≤ N.size
  obj : Call objectCode (.pair (Probe.header k N u) b)
    (.pair g (.pair (σ N z.call.n z.call.m y) b)) (allowance k N (limit k N))
  valid : BitYFlagMark.Valid z.call.a (metaFn (σ N z.call.n z.call.m y)) (validPrice k N)
  flag : Call flagCode (.pair (Probe.header k N u) b) f (flagTime k N)
  ready : BitYFlag.Ready z.call.F f (flagPrice k N)

namespace Job

def ctx (s : Job) := T.pair (Probe.header s.k s.N s.u) s.b
def env (s : Job) := T.pair .nil s.ctx
def w (s : Job) := basis s.k s.N
def den (s : Job) := Rational.Build.Prepare.source s.z.call.F
def data (s : Job) := Order.Params.data s.N s.z

theorem source : Fast env w ctx := Fast.right (x:=fun _=>.nil) Fast.input

theorem idx : Fast env w (fun s=>num s.k) :=
  ⟨.fst (.snd (.fst (.snd .arg))),_,.const 6,fun _ _=>Within.arg.right.left.right.left⟩
theorem number : Num env w Job.N :=
  ⟨Small.scale.mono (by intro s; unfold w basis;omega),.snd (.snd (.fst (.snd .arg))),
    _,.const 6,fun _ _=>Within.arg.right.left.right.right⟩
theorem readFlag : Fast env w Job.f := by
  have a : Small w (fun s=>flagTime s.k s.N) := Small.scale.mono (by intro s;unfold w basis;omega)
  refine ⟨.app (.literal flagCode) (.snd .arg),_,a.add (.const 6),?_⟩
  exact fun s c=> (s.flag.run Within.literal Within.arg.right).mono (by omega)

theorem fields : Fast env w (fun s=>cells s.data) ∧ Fast env w (fun s=>cells s.den) :=
  Make.streams (k:=Job.k) (N:=Job.N) (z:=Job.z) number readFlag
    (K:=fun s=>flagPrice s.k s.N) (Small.scale.mono (by intro s;unfold w basis;omega))
    Job.ready Job.big Job.deg

theorem quota : Fast env w (fun s=>num (raw s.k s.N)) := by
  have a : Small w (fun s=>rawCost s.k s.N) := Small.scale.mono (by intro s;unfold w basis;omega)
  obtain ⟨p,_,hp,ep⟩ := idx
  obtain ⟨q,_,hq,eq⟩ := number.fast
  exact ⟨_,_,(hp.add hq).add a,fun s c=>BitYPublic.Plan.raw_run (ep s c) (eq s c)⟩

theorem mark : Fast env w (fun s=>num s.z.call.mark) := by
  let h := fun s : Job=>s.z.call
  have a : Small w (fun s=>allowance s.k s.N (limit s.k s.N)) :=
    Small.scale.mono (by intro s;unfold w basis;omega)
  have l : Small w (fun s=>s.k+s.N.size) := Small.scale.mono (by intro s;unfold w basis;omega)
  have d : Small w (fun s=>(h s).n) :=
    number.width.mono (fun s=>s.deg none)
  have m : Small w (fun s=>(h s).m) := by
    apply number.width.mono
    intro s
    have u : 0<s.N.size := Nat.size_pos.mpr (by have := s.big;omega)
    exact s.deg (some ⟨0,u⟩)
  have v : Small w (fun s=>validPrice s.k s.N) := Small.scale.mono (by intro s;unfold w basis;omega)
  have b := (((((l.add d).add m).add v).add (.const 2)).pow (BitYSeed.exp BitYFlagMark.mark.fast)).add (.const 6)
  let q := T.fst (.snd (.app (.literal objectCode) (.snd .arg)))
  let p := BitYFlagMark.read (.fst (.snd (.fst (.snd .arg)))) (.fst q)
    (.fst (.snd q)) (.fst (.snd (.snd q))) (.mk (.literal BitYSetup.metadata) q)
  refine ⟨p,_,((((a.add a).add a).add a).add b).add (.const 100),?_⟩
  intro s c
  let ρ := T.pair (env s) c
  have x : Within q ρ (σ s.N s.z.call.n s.z.call.m s.y) (allowance s.k s.N (limit s.k s.N)+8) :=
    ((s.obj.run Within.literal Within.arg.right).right.left).mono (by omega)
  have i : Within (.fst (.snd (.fst (.snd .arg)))) ρ (num s.k) 6 := Within.arg.right.left.right.left
  apply (BitYFlagMark.counted s.valid i x.left x.right.left x.right.right.left
    (Within.mk Within.literal x)).mono
  unfold BitYFlagMark.cost
  dsimp only [h]
  omega

end Job

inductive Part where
  | k | n | raw | mark | denoms | data
  deriving DecidableEq

def content (k N : ℕ) (z : Final k N) : Part → L
  | .k => bin k
  | .n => bin N
  | .raw => bin (raw k N)
  | .mark => bin z.call.mark
  | .denoms => Rational.Build.Prepare.source z.call.F
  | .data => Order.Params.data N z

theorem emits (p : Part) : Emits (fun _=>.nil) Job.ctx Job.w
    (fun s=>content s.k s.N s.z p) Job.ctx := by
  apply Fast.pair _ Job.source
  cases p <;> simp only [content,bin,Packing.Walk.cells_bits]
  · exact Job.idx
  · exact Job.number.fast
  · exact Job.quota
  · exact Job.mark
  · exact Job.fields.2
  · exact Job.fields.1

end BitTape.Supply
#print axioms BitTape.Supply.emits
