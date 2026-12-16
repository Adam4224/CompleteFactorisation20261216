module

public import BitTapePrivateDrawCode
public import BitTapePrivateSentinel
public import BitTapeGenusWord
public import BitXUncutSentinel
public import BitXUncutClass
public import BitXCursorOutput

@[expose] public section

/-! Decode the exact stopped class draw using the native short-read
margin. A completed rejection has an explicit nonempty option wrapper. -/
noncomputable section
namespace BitTape.Private.Class
open BitXCode (T num integer)
open BitYCost (Call Within)
open BitTape.Private.DrawCode (limits cursor)
open KalaiClassLaw (Reduced)
open PrivateCanonicalProduct (PairCode)
open FairStoppedSuffix (Reader)
open FairCursorLaw (fits)
open TreeIO (frame width)
set_option maxHeartbeats 5200000
set_option maxRecDepth 28000

def padding (N : ℕ) := List.replicate (BitXUncut.margin N) false
def header (k N : ℕ) := Sentinel.header (DrawCode.header k N) (padding N)
def horizon (k N : ℕ) := BoundedClassWord.horizon (KalaiOuterAcceptance.scale N) (limits k N)

def returned {N : ℕ} : Option (Reduced N) → T
  | none => .pair .nil .nil
  | some t => .pair (BitYPrivate.pairCodeTree (PairCode.ofAccepted t)) .nil

def trim : T :=
  let z := T.fst (.fst .arg)
  let a := T.fst z
  let r := T.fst (.snd z)
  .branch .arg (.literal .nil)
    (.branch (.fst .arg) (.literal (.pair .nil .nil))
      (.mk (.mk a (.mk r (.literal .nil))) (.literal .nil)))

def body : T := .app (.lam trim) (.app (.literal (Sentinel.headCode DrawCode.code)) .arg)
def code : T := .pair body .nil

theorem reader (rh : RiemannHypothesis) (grh : CharacterAbel.GRH) (k N : ℕ) :
    ∃ r : Reader (Option (Reduced N)), fits r (cursor rh grh k N) := by
  obtain ⟨r,h,_⟩ := NativeClassProposal.native rh grh N (limits k N)
  exact ⟨FairFiniteRetry.retry r (limits k N).outer,FairFiniteRetry.native h (limits k N).outer⟩

theorem consumed {rh : RiemannHypothesis} {grh : CharacterAbel.GRH} {k N : ℕ}
    {r : Reader (Option (Reduced N))} (f : fits r (cursor rh grh k N)) {w : List Bool} {a : Option (Reduced N)}
    (hit : r.read w=some (a,[])) : w.length≤horizon k N := by
  obtain ⟨B,agree⟩ := f
  let pad := List.replicate (B+horizon k N) false
  have room : B≤(w++pad).length := by simp [pad]; omega
  have localRoom : horizon k N≤(w++pad).length := by simp [pad]; omega
  have seen : r.read (w++pad)=some (a,pad) := BoundedNativeWord.read_append r w [] a hit pad
  have same := Option.some.inj ((agree (w++pad) room).symm.trans seen)
  have w' := ((BoundedClassWord.actual rh grh N (limits k N)) (w++pad) localRoom).1
  change (w++pad).length≤(cursor rh grh k N (w++pad)).2.length+horizon k N at w'
  rw [same,List.length_append] at w'
  dsimp only at w'
  omega

private theorem trim_none (ρ : T) : Within trim (frame trim .nil ρ) .nil 35 :=
  (Within.arg.no Within.literal).mono (by decide)

private theorem trim_reject (ρ : T) :
    Within trim (frame trim (.pair .nil .nil) ρ) (returned (none : Option (Reduced 0))) 35 :=
  (Within.arg.yes (Within.arg.left.no Within.literal)).mono (by decide)

private theorem trim_accept {N : ℕ} {z : T} (t : Reduced N) (h : BitYClassRetry.answer t z) (ρ : T) :
    Within trim (frame trim (.pair (.pair z .nil) .nil) ρ) (returned (some t)) 35 := by
  let e := frame trim (.pair (.pair z .nil) .nil) ρ
  have zRep : Within (.fst (.fst .arg)) e z 4 := Within.arg.left.left
  have a : Within (.fst (.fst (.fst .arg))) e (num t.a) 5 := by rw [←h.1]; exact zRep.fst
  have r : Within (.fst (.snd (.fst (.fst .arg)))) e (integer t.r) 6 := by rw [←h.2]; exact zRep.snd.fst
  exact (Within.arg.yes (Within.arg.left.yes ((a.mk (r.mk Within.literal)).mk Within.literal))).mono (by decide)

def bill (k N len : ℕ) := Sentinel.bill (DrawCode.visits k N) len (BitXUncut.margin N)+50

theorem check {k N : ℕ} {rh : RiemannHypothesis} {grh : CharacterAbel.GRH}
    {r : Reader (Option (Reduced N))} (odd : Odd N) (same : fits r (cursor rh grh k N)) (w : List Bool) :
    Call code (.pair (header k N) (.bits w)) (match r.read w with
      | none => .nil | some a => returned a.1) (bill k N w.length) := by
  let e := frame body (.pair (header k N) (.bits w)) .nil
  let pad := padding N
  let work := cursor rh grh k N (w++pad)
  obtain ⟨v,hit,x,eq,rel⟩ := DrawCode.counted (k:=k) odd rh grh (w++pad)
  change v=.pair x (.bits work.2) at eq
  subst v
  have trial := (Sentinel.run (w:=w) (pad:=pad) hit).run
    (Within.literal (ρ:=e)) Within.arg
  have safety := BitXUncut.Blocks.class_safe rh grh N (limits k N)
  have agreement := BitXCursor.of_fits same
  have exactRead := congrFun (BitXUncut.sentinel_exact safety agreement) w
  change BitXUncut.stripMargin (BitXUncut.margin N) (some work)=r.read w at exactRead
  have length : pad.length=BitXUncut.margin N := List.length_replicate
  rw [←length] at exactRead
  by_cases room : pad.length≤work.2.length
  · rw [Sentinel.admitted,ite_eq_left room] at trial
    rw [show BitXUncut.stripMargin pad.length (some work)=
      some (work.1,work.2.take (work.2.length-pad.length)) by simp [BitXUncut.stripMargin,room]] at exactRead
    rw [←exactRead]
    rcases rel with ⟨nil,rfl⟩|⟨t,z,seen,rfl,hr⟩
    · change work.1=none at nil
      rw [nil]
      exact Call.body ((Within.app Within.lam trial (trim_reject e)).mono (by unfold bill; rw [length];omega))
    · change work.1=some t at seen
      rw [seen]
      exact Call.body ((Within.app Within.lam trial (trim_accept t hr e)).mono (by unfold bill; rw [length];omega))
  · rw [Sentinel.admitted,ite_eq_right room] at trial
    rw [show BitXUncut.stripMargin pad.length (some work)=none by simp [BitXUncut.stripMargin,room]] at exactRead
    rw [←exactRead]
    exact Call.body ((Within.app Within.lam trial (trim_none e)).mono (by unfold bill; rw [length];omega))

theorem width_int (z : ℤ) : width (integer z)≤4*z.natAbs.size+5 := by
  cases z with
  | ofNat n =>
    have h := Genus.width_num n
    simp only [integer,T.bit,Bool.false_eq_true,ite_false,TreeIO.pair_width,TreeIO.nil_width]
    change 1+width (num n)+1≤4*n.size+5
    omega
  | negSucc n =>
    have le : n.size≤(n+1).size := Nat.size_le_size (by omega)
    have h : width (num n)≤4*(n+1).size+1 :=
      (Genus.width_num n).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 le) 1)
    change width (.pair (.bit true) (num n))≤4*(n+1).size+5
    simp only [T.bit,ite_true,TreeIO.pair_width,TreeIO.nil_width]
    omega

theorem class_width {N : ℕ} (a : Reduced N) : a.a.size≤N.size+3 ∧ a.r.natAbs.size≤N.size+3 := by
  have h : a.a^2≤4*N := a.leading_square_bound
  have hn : a.a≤4*N := by nlinarith
  have k := (Nat.size_le_size hn).trans (BitYArithmetic.size_mul 4 N)
  rw [show Nat.size 4=3 from rfl] at k
  have p := a.lower
  have q := a.upper
  exact ⟨by omega,((Nat.size_le_size (show a.r.natAbs≤a.a by omega)).trans (by omega))⟩

theorem width_returned {N : ℕ} (a : Option (Reduced N)) : width (returned a)≤20*(N.size+5) := by
  cases a with
  | none => unfold returned; rw [TreeIO.pair_width,TreeIO.nil_width]; omega
  | some r =>
    have fit := class_width r
    have ha := Genus.width_num r.a
    have hr := width_int r.r
    simp only [returned,BitYPrivate.pairCodeTree,TreeIO.pair_width,TreeIO.nil_width]
    change width (num r.a)+(width (integer r.r)+1+1)+1+1+1≤_
    omega

theorem width_header (k N : ℕ) :
    width (header k N)≤4*(N.size+(BitPrivateInitializedSlot.raw k N).size+BitXUncut.margin N)+5 := by
  have h := Genus.width_num N
  have f := Genus.width_num (BitPrivateInitializedSlot.raw k N)
  have p := Genus.width_bits (padding N)
  simp only [padding,List.length_replicate] at p
  simp only [header,Sentinel.header,DrawCode.header,padding,TreeIO.pair_width]
  omega

end BitTape.Private.Class
#print axioms BitTape.Private.Class.check
