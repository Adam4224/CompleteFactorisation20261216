module

public import BitTapePackSerial
public import BitTapeOrderParams
public import BitYReconstructProposal
public import BitYReconstructItinerary
public import BitTapeGenusWord
public import BitYReconstructKeyDenom
public import BitYPreResidue
public import BitYReconstructArchivePaid
public import BitTapeRationalPrepare

@[expose] public section

/-! Serialise the signed low word of a resident proposal. -/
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
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 120000

variable {S : Type} {e : S → T} {w : S → ℕ}

theorem signed {a : S → ℤ} (h : Signed e w a) :
    Fast e w (fun s=>cells (Order.Add.term (a s))) := by
  have tag (z : ℤ) : integer z = .pair (.bit (Rect.Signed.sign z)) (integer z).right := by
    cases z with
    | ofNat n =>
      have z : Rect.Signed.sign (.ofNat n) = false := decide_eq_false (not_lt.mpr (Int.natCast_nonneg n))
      rw [z];rfl
    | negSucc n => simp [integer,Rect.Signed.sign];rfl
  have pos := Packing.first (BitYList.equal h.fast fun s=>tag (a s))
  simp only [Order.Stream.term_eq,Packing.Walk.cells_bits, Order.Stream.digits]
  exact pos.pair h.abs.fast

theorem signed_size {a : S → ℤ} (h : Signed e w a) :
    Small w (fun s=>(Order.Add.term (a s)).length) := by
  simpa [Order.Stream.term_eq,Order.Stream.digits,bits] using h.width.add (.const 1)

theorem process {a : S → List ℤ} {m : S → ℕ} (h : Fast e w (fun s=>BitYReconstruct.wordTree (a s)))
    (sm : Small w m) (len : ∀ s,(a s).length ≤ m s)
    (fit : ∀ s,∀ z∈a s,z.natAbs.size ≤ m s) :
    Fast e w (fun s=>cells (word (a s))) ∧ Small w (fun s=>(word (a s)).length) := by
  have hh : Fast e w (fun s=>BitYList.tree integer (a s)) :=
    BitYList.equal h (fun s=>Packing.list_eq integer (a s))
  constructor
  · have eq (xs : List ℤ) :
        xs.foldr (fun x t=>record x++t) ([] : L)=word xs := by
      induction xs <;> simp_all only [List.foldr_cons,List.foldr_nil,Order.Stream.word_nil,
        Order.Stream.word_cons]
    apply BitYList.equal (x:=fun s=>cells ((a s).foldr (fun x t=>record x++t) ([] : L))) _
      (fun s=>congrArg cells (eq _))
    let step := fun (_ : S) (x : ℤ) (t : L)=>record x++t
    let v := fun (_ : S)=>cells
    let b := fun (_ : S)=>([] : L)
    apply BitYList.fold (val:=v) (step:=step) (start:=b) (sm.mono len) hh (Fast.const .nil)
    have f : Signed (BitYList.ctx (f:=a) e integer v step b) (fun u=>w u.s) (fun u=>u.x) :=
      ⟨(sm.pull BitYList.Node.s).mono (fun u=>fit u.s u.x (u.mem.subset List.mem_cons_self)),
       BitYList.front⟩
    have z := Packing.append (signed_size f) (signed f) (Packing.cons .last
      (BitYList.previous (f:=a) (e:=e) (w:=w) (pack:=integer) (val:=v) (step:=step) (start:=b)))
    exact BitYList.equal z fun u=>by simp only [step,v,record,List.append_assoc,List.singleton_append]
  · apply (sm.mul (sm.add (.const 2))).mono
    intro s
    apply le_trans _ (Nat.mul_le_mul_right _ (len s))
    have bound (xs : List ℤ) (ok : ∀ z∈xs,z.natAbs.size ≤ m s) :
        (word xs).length ≤ xs.length*(m s+2) := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have k := ih (fun z hz=>ok z (List.mem_cons_of_mem x hz))
        have g := ok x List.mem_cons_self
        rw [Order.Stream.word_cons,record,List.length_append,List.length_append,
          Order.Stream.term_eq,List.length_cons,List.length_cons,Nat.succ_mul]
        simp only [bits, Order.Stream.digits, List.length_map,List.length_cons,
          BitXHeap.encode_length,List.length_nil]
        omega
    exact bound _ (fit s)


variable {J : S → Type} {pack : (s : S) → J s → T} {ls : (s : S) → List (J s)}
  {a : (s : S) → J s → L}

def localInput (e : S → T) (pack : (s : S) → J s → T) (r : Sigma J) :=
  T.pair (e r.1) (pack r.1 r.2)

theorem flatten (len : Small w (fun s => (ls s).length))
    (source : Fast e w (fun s => BitYReconstruct.listTree (pack s) (ls s)))
    (size : Small (fun r : Sigma J=>w r.1) (fun r=>(a r.1 r.2).length))
    (next : Fast (localInput e pack) (fun r => w r.1) (fun r => cells (a r.1 r.2))) :
    Fast e w (fun s=>cells ((ls s).flatMap (a s))) := by
  let U := Sigma fun s=>J s × L
  let t := fun r : U => T.pair (e r.1) (.pair (pack r.1 r.2.1) (cells r.2.2))
  let u := fun r : U => Sigma.mk r.1 r.2.1
  have src : Fast t (fun r=>w r.1) t := Fast.input
  have z : Fast t (fun r=>w r.1) (fun r=>localInput e pack (u r)) :=
    (Packing.first src).pair (Packing.first (Packing.second src))
  have step := Packing.append (size.pull u) (Fast.bind u z next) (Packing.second (Packing.second src))
  obtain ⟨q,_,hq,sq⟩ := source
  obtain ⟨p,_,⟨d,hd⟩,hp⟩ := step
  have price := (((Small.scale (w:=w)).add (.const 2)).pow d).add (.const 24)
  refine ⟨.app (.lam (BitYList.loop (.literal .nil) p)) q,_,
    ((hq.add ((Small.const 11).add (len.mul price))).add (.const 2)),?_⟩
  intro s c
  let env := T.pair (e s) c
  let loop := BitYList.loop (.literal .nil) p
  have all (xs : List (J s)) :
      Within loop (.pair (BitYReconstruct.listTree (pack s) xs) (.pair loop env))
        (cells (xs.flatMap (a s))) (11+xs.length*((w s+2)^d+24)) := by
    induction xs with
    | nil =>
      exact (Within.no .arg (Within.app .lam Within.outer.left Within.literal)).mono (by simp)
    | cons x xs ih =>
      let r : U := ⟨s,x,xs.flatMap (a s)⟩
      have last : ∀ b, Within p (.pair (t r) b) (cells (a s x ++ xs.flatMap (a s))) ((w s+2)^d) :=
        fun b => (hp r b).mono (hd r)
      refine (Within.yes Within.arg (Within.app .lam
        (Within.outer.left.mk (Within.arg.left.mk (Within.app .self Within.arg.right ih))) (last _))).mono ?_
      rw [List.length_cons,Nat.succ_mul]
      omega
  exact (Within.app .lam (sq s c) (all (ls s))).mono (by omega)


structure Encoded (e : S → T) (w : S → ℕ) (a : S → L) : Prop where
  fast : Fast e w (fun s=>cells (a s))
  small : Small w (fun s=>(a s).length)

namespace Encoded
variable {a b : S → L}
theorem of_int {x : S → ℤ} (h : Signed e w x) : Encoded e w (fun s=>Order.Add.term (x s)) :=
  ⟨signed h,signed_size h⟩

theorem serial {x : S → ℕ} (h : Num e w x) :
    Encoded e w (fun s=>bits (Pick.Content.nat.put (x s))) := by
  have width := (((Small.const 4).mul h.width).add (.const 1)).mono
    (g:=fun s=>TreeIO.width (num (x s))) (fun _=>Genus.width_num _)
  have t := Packing.nat_serial x (fun _=>[]) h.fast width (Fast.const .nil)
  refine ⟨by simpa only [List.append_nil] using t,?_⟩
  apply ((Small.const 2).mul (h.width.add (.const 1))).mono
  intro s
  rw [Verify.bits_length]
  exact Pick.Content.nat_bound _

theorem push (x : Encoded e w a) (y : Encoded e w b) :
    Encoded e w (fun s=>(a s).reverse++Cell.sep::b s) :=
  ⟨Packing.rev_append x.small x.fast (Packing.cons .sep y.fast),
   by simpa only [List.length_append,List.length_reverse,List.length_cons]
     using x.small.add (y.small.add (.const 1))⟩

theorem endList : Encoded e w (fun _=>[]) := ⟨.const _,.const _⟩

theorem block {c d f : S → L} (ha : Encoded e w a) (hb : Encoded e w b)
    (hc : Encoded e w c) (hd : Encoded e w d) (hf : Encoded e w f) :
    Encoded e w (fun s=>Order.Params.piece (a s) (b s) (c s) (d s) (f s)) := by
  simpa only [Order.Params.piece,List.append_assoc,List.cons_append,List.nil_append] using
    ha.push (hb.push (hc.push (hd.push (hf.push endList))))
end Encoded

open BitYFamily (slot)

variable {N K : S → ℕ} {F : (s : S) → Family (N s) (N s).size}
  {j : (s : S) → FieldSlot (N s).size} {f : S → T}

theorem slot_num (n : Num e w N) (tag : Fast e w (fun s=>slot (j s))) :
    Num e w (fun s=>slotID (j s)) := by
  obtain ⟨p,_,hp,ep⟩ := tag
  exact ⟨n.width.bits.mono (fun s=>BitYReconstructArchive.slot_width (j s)),
    _,_,(hp.add ((Small.const 15).mul n.width.bits)).add (.const 30),
    fun s c=>BitYReconstructArchive.slot_run (field:=j s) (ep s c)⟩

theorem read_den (h : Fast e w f) (sk : Small w K)
    (r : ∀ s,BitYFlag.Ready (F s) (f s) (K s)) (tag : Fast e w (fun s=>slot (j s))) :
    Num e w (fun s=>((F s).proposal (j s)).Q) := by
  obtain ⟨p,_,hp,ep⟩ := h
  obtain ⟨q,_,hq,eq⟩ := tag
  exact ⟨sk.mono (fun s=>(Classical.choice (r s (j s))).Q),
    _,_,((hp.add hq).add sk).add (.const 4),
    fun s c=>BitYReconstruct.Key.access_run (s:=j s) (r s) (ep s c) (eq s c)⟩

theorem proposal (n : Num e w N) (h : Fast e w f) (sk : Small w K)
    (r : ∀ s,BitYFlag.Ready (F s) (f s) (K s)) (tag : Fast e w (fun s=>slot (j s)))
    (big : ∀ s,1<N s) (deg : ∀ s,(F s).level (j s) ≤ (N s).size) :
    Fast e w (fun s=>proposalTree ((F s).proposal (j s))) ∧
      Small w (fun s=>proposalFee (N s) ((F s).level (j s)) (K s)) := by
  obtain ⟨d,hd⟩ := BitYReconstruct.proposal_poly
  have small := ((((n.width.add (n.width.mono deg)).add sk).add (.const 2)).pow d).mono
    (fun s=>hd (N s) ((F s).level (j s)) (K s))
  obtain ⟨p,_,hp,ep⟩ := h
  obtain ⟨q,_,hq,eq⟩ := tag
  obtain ⟨t,_,ht,et⟩ := n.fast
  have fee := ((hp.add hq).add sk)
  let input := T.mk t (.mk (.app p.fst q) (.app p.snd.fst q))
  refine ⟨⟨.app (.lam BitYReconstruct.proposalInit) input,_,
    (((ht.add fee).add fee).add small).add (.const 20),?_⟩,small⟩
  intro s c
  obtain ⟨a⟩ := r s (j s)
  exact (Within.app .lam ((et s c).mk ((a.level.run (ep s c).fst (eq s c)).mk
    (a.proposal.run (ep s c).snd.fst (eq s c))))
    (BitYReconstruct.proposal_counted (big s) a _)).mono (by omega)

namespace Make

open BitYBackend (Final Focus)
open BitYFamily (slot)
open LiteralArchiveSquare (itinerary)
variable {k N K : S → ℕ} {z : (s : S) → Final (k s) (N s)}
  {j : (s : S) → FieldSlot (N s).size} {f : S → T}

theorem make (n : Num e w N) (h : Fast e w f) (sk : Small w K)
    (r : ∀ s,BitYFlag.Ready (z s).call.F (f s) (K s))
    (tag : Fast e w (fun s=>slot (j s)))
    (big : ∀ s,1<N s) (deg : ∀ s,(z s).call.F.level (j s) ≤ (N s).size) :
    Encoded e w (fun s=>Order.Params.entry ⟨(z s).call,j s⟩) := by
  let P := fun s=>(z s).call.F.proposal (j s)
  let v := fun s=>((P s).A : ZMod (N s))*(P s).m
  obtain ⟨q,sm⟩ := proposal n h sk r tag big deg
  have sizes := fun s=>BitYReconstruct.proposal_bound (big s) (Classical.choice (r s (j s)))
  have a : Signed e w (fun s=>(P s).A) :=
    ⟨sm.mono fun s=>(sizes s).1,Packing.first (Packing.second q)⟩
  have b : Num e w (fun s=>(v s).val) := by
    refine ⟨n.width.mono ?_,BitYList.equal (Packing.second (Packing.second q)) ?_⟩
    · intro s
      let _ := (z s).call.nz
      exact Nat.size_le_size (ZMod.val_lt (v s)).le
    · intro s
      exact BitYPre.residue_pos (by have := big s;omega) (v s)
  have d : Encoded e w (fun s=>word (LiteralPhysicalFieldData.low (P s))) := by
    obtain ⟨x,y⟩ := process (a:=fun s=>LiteralPhysicalFieldData.low (P s)) (Packing.first q) sm
      (fun s=>(sizes s).2.1) (fun s=>(sizes s).2.2)
    exact ⟨x,y⟩
  exact (Encoded.serial (slot_num n tag)).block (Encoded.of_int (BitYMetadata.cast n))
    (Encoded.of_int (BitYMetadata.cast b)) d (Encoded.of_int a)

theorem keys (m : ℕ) : (itinerary m).map slotID = List.range (m+1) := by
  apply List.ext_getElem
  · simp [itinerary]
  · rintro (_|i) h₁ h₂ <;> simp [itinerary,slotID]

theorem sources {n : S → ℕ} (sn : Small w n) (hn : Num e w n) :
    Fast e w (fun s=>BitYReconstruct.listTree slot (itinerary (n s))) := by
  obtain ⟨p,_,hp,ep⟩ := hn.fast
  have b := ((sn.mul (((Small.const 30).mul sn.bits).add (.const 36))).add (.const 7))
  exact ⟨_,_,hp.add ((b.add ((Small.const 20).mul sn)).add (.const 20)),
    fun s c=>BitYReconstruct.slots_counted (ep s c)⟩

theorem streams (n : Num e w N) (h : Fast e w f) (sk : Small w K)
    (r : ∀ s,BitYFlag.Ready (z s).call.F (f s) (K s))
    (big : ∀ s,1<N s) (deg : ∀ s,∀ i,(z s).call.F.level i ≤ (N s).size) :
    Fast e w (fun s=>cells (Order.Params.data (N s) (z s))) ∧
    Fast e w (fun s=>cells (Rational.Build.Prepare.source (z s).call.F)) := by
  let J := fun s=>FieldSlot (N s).size
  let fn := fun (s : S) (i : J s)=>slot i
  let base := fun p : Sigma J=>p.1
  have input : Fast (localInput e fn) (fun p=>w p.1) (localInput e fn) := Fast.input
  have g : Fast (localInput e fn) (fun p=>w p.1) (fun p=>e p.1) := Packing.first input
  have tag : Fast (localInput e fn) (fun p=>w p.1) (fun p=>slot p.2) := Packing.second input
  have u := n.bind base g
  have a := Fast.bind base g h
  have l : Small w (fun s=>(itinerary (N s).size).length) := by
    simpa only [itinerary,List.length_cons,List.length_map,List.length_finRange] using
      n.width.add (.const 1)
  have src := sources n.width n.size
  have res := make (z:=fun p=>z p.1) (j:=fun p=>p.2) u a (sk.pull base)
    (fun p=>r p.1) tag (fun p=>big p.1) (fun p=>deg p.1 p.2)
  let row := fun (s : S) (i : J s)=>Order.Params.entry ⟨(z s).call,i⟩
  let den := fun (s : S) (i : J s)=>bits (Pick.Content.nat.put (((z s).call.F.proposal i).Q))
  have q := Encoded.serial (read_den (F:=fun p=>(z p.1).call.F) (j:=fun p=>p.2)
    a (sk.pull base) (fun p=>r p.1) tag)
  refine ⟨flatten (pack:=fn) (a:=row) l src res.small res.fast,
    BitYList.equal (flatten (pack:=fn) (a:=den) l src q.small q.fast) ?_⟩
  intro s
  rw [Rational.Build.Prepare.source,←keys,List.flatMap_map]
  simp only [Family.denominator_slot]
  rfl

end Make
end BitTape.Supply
#print axioms BitTape.Supply.Make.streams
