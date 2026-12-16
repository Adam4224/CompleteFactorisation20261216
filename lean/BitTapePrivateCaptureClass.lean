module

public import BitTapeTreeCubic
public import BitTapeGenusWord
public import BitTapePrivateClass
public import BitYPublicPlanRate

@[expose] public section

/-! A slot regenerates the short class header from binary k and N.
The false padding belongs to its local tape. -/
noncomputable section
namespace BitTape.Private.Capture.ClassCall
open BitXCode (T num)
open BitYCost (Call Within)
open TreeIO (state width)
open BitTape.Private.Class (returned)
open BitYPublic.Plan (rawCost)
open KalaiClassLaw (Reduced)
open BitYBackend (Rate)
set_option maxHeartbeats 3600000
set_option maxRecDepth 28000

def zerosBody := T.branch .arg (.literal .nil)
  (.mk (.literal .nil) (.app .self (.app BitXCode.predCode .arg)))
def zerosCode := T.pair zerosBody .nil

theorem zeros (n W : ℕ) (h : n.size≤W) :
    Call zerosCode (num n) (.bits (List.replicate n false)) ((n+1)*(15*W+20)) := by
  induction n with
  | zero =>
    apply Call.body
    have z : Within .arg (TreeIO.frame zerosBody (num 0) .nil) .nil 2 :=
      BitXCode.num_zero ▸ Within.arg
    exact (z.no Within.literal).mono (by omega)
  | succ n ih =>
    apply Call.body
    let e := TreeIO.frame zerosBody (num (n+1)) .nil
    have u : Within .arg e (num (n+1)) 2 := .arg
    have prev := BitYPre.pred_visit u
    rw [Nat.add_sub_cancel] at prev
    have self : Within .self e zerosCode 2 := .self
    have q := (ih ((Nat.size_le_size (Nat.le_succ _)).trans h)).run self prev
    refine (u.positive (Nat.succ_pos _) (Within.mk (Within.literal (y:=.nil)) q)).mono ?_
    rw [Nat.succ_mul (n+1)]
    omega

def readSize (x : T) := T.app BitXCode.sizeCode x
def margin (x : T) : T :=
  let start := T.app (.app BitXCode.addCode (readSize x)) (.literal (num 2))
  let four := T.app (.app BitXCode.mulCode (.literal (num 4))) start
  .app (.app BitXCode.addCode four) (.literal (num 2))

def body : T :=
  let k := T.fst .arg
  let n := T.snd .arg
  let raw := T.app (.app (BitYPublic.Plan.code BitYPublic.Plan.quota) k) n
  let pad := T.app (.literal zerosCode) (margin n)
  .mk (.mk (.literal .nil) (.mk (.mk n raw) pad)) (.literal (.bit true))
def code := T.pair body .nil
def block := (TreeIO.body code).draw.seq Class.block

def prepVisits (k N : ℕ) := rawCost k N+10000*(N.size+20)^2
def price (k N : ℕ) := TreeIO.bill code (.pair (num k) (num N)) (ScanReader.buffer (Class.header k N) []) true
  (prepVisits k N)+1+Class.price k N



theorem prepare (k N : ℕ) :
    Call code (.pair (num k) (num N)) (.pair (ScanReader.buffer (Class.header k N) []) (.bit true)) (prepVisits k N) := by
  apply Call.body
  let e := TreeIO.frame body (.pair (num k) (num N)) .nil
  have t : Within .arg e (.pair (num k) (num N)) 2 := .arg
  have raw := BitYPublic.Plan.raw_run t.left t.right
  have size := BitYPre.size_apply t.right
  have start := BitYPre.add_apply size (Within.literal (y:=num 2))
  have four := BitYPre.mul_apply (Within.literal (y:=num 4)) start
  have bumped := BitYPre.add_apply four (Within.literal (y:=num 2))
  have addWidth := BitYPre.size_self (N.size+2)
  have mulWidth := BitYPre.size_self (4*(N.size+2))
  have padWidth := BitYPre.size_self (BitXUncut.margin N)
  have ds : (2:ℕ).size=2 := by decide
  have fs : (4:ℕ).size=3 := by decide
  rw [ds,fs] at bumped
  have pad := (zeros (BitXUncut.margin N) _ padWidth).run Within.literal bumped
  have next := (Within.literal (y:=T.nil)).mk ((t.right.mk raw).mk pad)
  refine (next.mk (Within.literal (y:=T.bit true))).mono ?_
  unfold prepVisits BitXUncut.margin
  nlinarith only [addWidth,mulWidth,BitYPre.size_self N.size, Nat.zero_le N.size]

theorem run {k N : ℕ} (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (odd : Odd N)
    {w t : List Bool} {r : Option (Reduced N)} (margin : BitXUncut.margin N≤t.length)
    (hit : DrawCode.cursor rh grh k N w=(r,t)) :
    ∃ u,w=u++t ∧ block.Exec (state (.pair (num k) (num N)) true) (Class.output r) u (price k N) := by
  obtain ⟨u,wu,r⟩ := Class.exec rh grh odd margin hit
  have call := (TreeIO.one (prepare k N)).draw.seq r
  rw [List.nil_append] at call
  exact ⟨u,wu,call⟩



theorem price_rate {X : ℕ→Type} {k : ℕ} (late : 15≤k) :
    Rate (X:=X) 0 (fun N _=>price k N) := by
  let c := Rate.c (X:=X)
  let s := Rate.bits (X:=X)
  have z := (BitYPublic.Plan.raw_rate (X:=X) k).add
    ((c 10000).left ((s.add (c 20)).pow 2))
  have x : Rate (X:=X) 0 (fun N _=>width (.pair (num k) (num N))) := by
    apply (((c 4).left ((c k.size).add s)).add (c 3)).mono
    exact Filter.Eventually.of_forall fun N _=>by
      have h := Genus.width_num k
      have h' := Genus.width_num N
      rw [TreeIO.pair_width]
      omega
  have y : Rate (X:=X) 0 (fun N _=>width (ScanReader.buffer (Class.header k N) [])) := by
    apply (((c 4).left ((s.add (BitYPrivate.raw_width_rate k)).add Class.margin_rate)).add (c 7)).mono
    exact Filter.Eventually.of_forall fun N _=>by
      have h := Class.width_header k N
      change width (.pair .nil (Class.header k N))≤_
      simp only [TreeIO.pair_width,TreeIO.nil_width]
      omega
  have visits := ((((c 40).left x).add ((c 40).left y)).add z).add (c 40)
  have cubic : Rate (X:=X) 0 (fun N _=>TreeIO.cubic code
      (TreeIO.visits (.pair (num k) (num N)) (ScanReader.buffer (Class.header k N) []) (prepVisits k N))) := by
    have h := TreeIO.cubic_rate code visits
    rw [add_zero, add_zero] at h
    exact h
  refine (((cubic.add (Class.price_rate late)).add (c 1))).mono ?_
  exact Filter.Eventually.of_forall fun N _=>by
    unfold price
    have h := TreeIO.cubic_bound code (.pair (num k) (num N)) (ScanReader.buffer (Class.header k N) [])
      true (prepVisits k N) _ le_rfl
    omega

end BitTape.Private.Capture.ClassCall
