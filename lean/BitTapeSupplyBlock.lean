module

public import BitTapeSupplyJob

@[expose] public section

/-! Write six separate tapes from the same read-only packet.
The retained long streams need no copying or scanning. -/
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
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 120000


open BitYBackend (Final)
open Probe.Cache (flagCode flagTime flagPrice validPrice objectCode allowance metaFn)
open BitYPublic.Plan (rawCost raw_rate)
open BitPrivateInitializedSlot (raw)
open BitYSetup (σ)
open Opening (limit)
open Filter
open Packing (Emits)
open BitTape.Compact (bin)
variable {k N M : ℕ}

instance : Fintype Part :=
  ⟨{.k,.n,.raw,.mark,.denoms,.data},by intro i;cases i <;> simp⟩

abbrev Port := Option Part
def bank (x a b c d e f : L) : Store Port Cell
  | none => x
  | some .k => a
  | some .n => b
  | some .raw => c
  | some .mark => d
  | some .denoms => e
  | some .data => f

def initial (x : T) := bank (tape x) [] [] [] [] [] []
def ready (x : T) (z : Final k N) := bank (tape x) (bin k) (bin N) (bin (raw k N))
  (bin z.call.mark) (Rational.Build.Prepare.source z.call.F) (Order.Params.data N z)

def wire (p : Part) : Link Packing.Once.Port Port where
  toSlot
    | .x => some none
    | .out => some (some p)
  fromSlot
    | none => some .x
    | some j => if p=j then some .out else none
  forward := by intro i j h;cases i <;> cases h <;> simp
  backward := by
    rintro (_|j) i h
    · cases h;rfl
    · by_cases e : p=j
      · subst j; simp at h;subst i;rfl
      · simp [e] at h

def one (p : Part) := (wire p).subcall (Packing.Once.block (emits p).code)
def work (p : Part) (m : ℕ) := Packing.Once.price (emits p).code ((emits p).fee m)
def block := ((((((((((one .k).seq (one .n))).seq (one .raw))).seq (one .mark))).seq (one .denoms))).seq (one .data))
def price (m : ℕ) := work .k m+1+work .n m+1+work .raw m+1+work .mark m+1+work .denoms m+1+work .data m

private theorem six (m : ℕ) (x : L) (f : Part → L)
    (e : ∀ p, (Packing.Once.block (emits p).code).Exec (Packing.Once.bank x [])
      (Packing.Once.bank x (f p)) (work p m)) :
    block.Exec (bank x [] [] [] [] [] [])
      (bank x (f .k) (f .n) (f .raw) (f .mark) (f .denoms) (f .data)) (price m) := by
  have r0 : (one .k).Exec (bank x [] [] [] [] [] [])
      (bank x (f .k) [] [] [] [] []) (work .k m) :=
    (wire .k).subrun (e .k) (by intro j;cases j <;> rfl) (by intro j;cases j <;> rfl)
      (by rintro (_|j) h;cases h;cases j <;> first | rfl | cases h)
  have r1 : (one .n).Exec (bank x (f .k) [] [] [] [] [])
      (bank x (f .k) (f .n) [] [] [] []) (work .n m) :=
    (wire .n).subrun (e .n) (by intro j;cases j <;> rfl) (by intro j;cases j <;> rfl)
      (by rintro (_|j) h;cases h;cases j <;> first | rfl | cases h)
  have r2 : (one .raw).Exec (bank x (f .k) (f .n) [] [] [] [])
      (bank x (f .k) (f .n) (f .raw) [] [] []) (work .raw m) :=
    (wire .raw).subrun (e .raw) (by intro j;cases j <;> rfl) (by intro j;cases j <;> rfl)
      (by rintro (_|j) h;cases h;cases j <;> first | rfl | cases h)
  have r3 : (one .mark).Exec (bank x (f .k) (f .n) (f .raw) [] [] [])
      (bank x (f .k) (f .n) (f .raw) (f .mark) [] []) (work .mark m) :=
    (wire .mark).subrun (e .mark) (by intro j;cases j <;> rfl) (by intro j;cases j <;> rfl)
      (by rintro (_|j) h;cases h;cases j <;> first | rfl | cases h)
  have r4 : (one .denoms).Exec (bank x (f .k) (f .n) (f .raw) (f .mark) [] [])
      (bank x (f .k) (f .n) (f .raw) (f .mark) (f .denoms) []) (work .denoms m) :=
    (wire .denoms).subrun (e .denoms) (by intro j;cases j <;> rfl) (by intro j;cases j <;> rfl)
      (by rintro (_|j) h;cases h;cases j <;> first | rfl | cases h)
  have r5 : (one .data).Exec (bank x (f .k) (f .n) (f .raw) (f .mark) (f .denoms) [])
      (bank x (f .k) (f .n) (f .raw) (f .mark) (f .denoms) (f .data)) (work .data m) :=
    (wire .data).subrun (e .data) (by intro j;cases j <;> rfl) (by intro j;cases j <;> rfl)
      (by rintro (_|j) h;cases h;cases j <;> first | rfl | cases h)
  exact (((((r0.seq r1).seq r2).seq r3).seq r4).seq r5)

theorem run (s : Job) (m : ℕ) (h : s.w ≤ m) (w : width s.ctx ≤ m)
    (q : ∀ p,(content s.k s.N s.z p).length≤ m) :
    block.Exec (initial s.ctx) (ready s.ctx s.z) (price m) := by
  have e (p : Part) := Packing.Once.exec ((emits p).step s h
    (show width .nil≤ m from le_trans (show width .nil ≤ width s.ctx by rw [TreeIO.nil_width,Job.ctx,TreeIO.pair_width];omega) w) w w (q p))
  let x := tape s.ctx
  let f := content s.k s.N s.z
  exact six m x f e

theorem price_rate {X : ℕ→Type} {m : Cost X} (r : Rate 0 m) :
    Rate 0 (fun N z=>price (m N z)) := by
  have h (p : Part) : Rate 0 (fun N z=>work p (m N z)) :=
    Packing.Once.price_rate _ ((emits p).fee_rate r)
  exact (((((((((((((((h .k).add (.c 1)).add (h .n))).add (.c 1)).add (h .raw))).add (.c 1)).add (h .mark))).add (.c 1)).add (h .denoms))).add (.c 1)).add (h .data))


open Rational.Build.Prepare (length)
open Rational.Build.Live (width_rate denominator_fit)
def total (k N : ℕ) (z : Final k N) (M : ℕ) :=
  M + basis k N + (raw k N).size + z.call.mark.size +
  (Rational.Build.Prepare.source z.call.F).length + (Order.Params.data N z).length

theorem total_rate (late : 15≤k) {f : Cost (Final k)} (a : Rate 0 f) :
    Rate 0 (fun N z=>total k N z (f N z)) := by
  have h := (width_rate late).pull (Y:=Final k) (fun _ z=>z.call)
  have c := Rate.c (X:=Final k)
  have d : Rate 0 (fun N (z : Final k N)=>(Rational.Build.Prepare.source z.call.F).length) :=
    ((Rate.bits.add (c 1)).left (((c 2).left h).add (c 1))).mono
      (Eventually.of_forall (fun _ z=>length z.call.F (denominator_fit z.call)))
  have m := (BitYBackend.Call.mark_rate late).pull (Y:=Final k) (fun _ z=>z.call)
  exact (((((a.add (basis_rate late)).add (BitYPrivate.raw_width_rate k)).add m.size).add d).add
    (Order.Params.data_rate late))

theorem complete (s : Job) (h : width s.ctx≤M) :
    block.Exec (initial s.ctx) (ready s.ctx s.z) (price (total s.k s.N s.z M)) := by
  apply run
  · unfold Job.w total;omega
  · unfold total;omega
  · intro p
    have := BitYSparse.self_size s.k
    cases p <;> simp only [content,Compact.bin_len,total,basis] <;> omega

def size (k N : ℕ) := Probe.size k N + Probe.Cache.room N + 1

theorem size_rate {X : ℕ→Type} (late : 15≤k) :
    Rate (X:=X) 0 (fun N _=>size k N) := by
  have b := Opening.bill_rate (X:=X) late
  have l : Rate (X:=X) 0 (fun N _=>limit k N) := ((Rate.c 10).left b).add (.c 1)
  exact ((((Rate.c 4).left ((l.add (.c k.size)).add Rate.bits)).add (.c 5)).add
    Probe.Cache.room_rate).add (.c 1)

variable [NeZero N] (l : Probe.Cache.Load k N) (x : l.D.Probes) {u : List Bool}

theorem ctx_size (geo : Probe.FieldsSmall k N) (short : u.length ≤ limit k N) :
    width (Probe.Cache.packet l x u) ≤ size k N := by
  have h : width (Probe.header k N u) ≤ Probe.size k N :=
    (Opening.buffer_size k N u).trans (by unfold Probe.size;omega)
  exact (TreeIO.pair_width _ _).le.trans (Nat.add_le_add_right
    (Nat.add_le_add h (Probe.Cache.small l x geo)) 1)

open Probe.Cache (Load Prepared packet)
open BitPublicAttempt (mainIndex auxiliaryIndex)

def tariff (N : ℕ) (z : Final k N) := price (total k N z (size k N))

theorem rate (late : 15≤k) : Rate 0 (tariff (k:=k)) :=
  price_rate (total_rate late (size_rate late))

def Valid (k N : ℕ) := ∀ [NeZero N] (l : Load k N) (x : l.D.Probes) (u t : List Bool),
    u.length ≤ limit k N → Prepared l x u → ∀ (p : (l.stage x t).Panel)
    (ws : BitYSparse.PivotData (l.stage x t).D) (suffix : List Bool)
    (arrive : p.piv=some (.row ws,suffix)) (marks : List (ℕ×ZMod 2)) (z : Final k N),
    z.call=p.call ws suffix arrive marks →
    block.Exec (initial (packet l x u)) (ready (packet l x u) z) (tariff N z)

theorem valid (late : 15≤k) : ∀ᶠ N : ℕ in atTop, Valid k N := by
  filter_upwards [Probe.fields_small late,BitYSparse.geometry_data late,eventually_gt_atTop 1]
    with N sm geom big
  intro nz l x u t short prep p ws suffix arrive marks z eq
  obtain ⟨y,g,_,_,_,ev,mv,fv,_,r⟩ := prep
  let b := Probe.Cache.data l x
  let f := Probe.Cache.familyTree l x y g
  have h (i : FieldSlot N.size) : z.call.F.level i ≤ N.size := by
    rw [eq]
    have d := (geom _ _ l.dn l.dm l.D i).1
    change LateOpenedFamilyBudget.levels (mainIndex N) (auxiliaryIndex k N) i ≤ N.size
    omega
  have obj : Call objectCode (packet l x u) (.pair g (.pair (σ N z.call.n z.call.m y) b))
      (allowance k N (limit k N)) := by rw [eq];exact ev
  have v : BitYFlagMark.Valid z.call.a (metaFn (σ N z.call.n z.call.m y)) (validPrice k N) := by
    rw [eq];exact mv
  have a : BitYFlag.Ready z.call.F f (flagPrice k N) := by rw [eq];exact r
  let s : Job := ⟨k,N,z,u,b,y,g,f,big,h,obj,v,fv,a⟩
  exact complete s (ctx_size l x sm short)


end BitTape.Supply
#print axioms BitTape.Supply.valid
#print axioms BitTape.Supply.rate
