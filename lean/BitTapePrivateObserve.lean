module

public import BitTapeScanTest

@[expose] public section

/-! A retained-header prefix observer that returns the successful local
payload. The call bound is required only for prefixes up to the budget. -/
noncomputable section
namespace BitTape.Private.Observe
open BitXCode (T)
open BitYCost (Within Call)
open BitTape.Pair (Port)
open TreeIO (width frame)
open BitYBackend (Rate Cost)
open FairStoppedSuffix (Reader)
open BitTape.ScanReader (waiting buffer state)
set_option maxHeartbeats 3300000
set_option maxRecDepth 24000

def Ready {A : Type} (r : Reader A) (p h : T) (c M W : ℕ) (R : A→T→Prop) : Prop :=
  ∀ w : List Bool, w.length≤M → ∃ y, Call p (.pair h (.bits w)) y c ∧ width y≤W ∧
    match r.read w with
    | none => y=.nil
    | some a => y≠.nil ∧ R a.1 y

def finishTree : T := .branch .arg
  (.mk (.fst .outer) (.literal (.bit true))) (.mk .arg (.literal (.bit false)))

def queryBody (p : T) : T :=
  let w := T.app (.lam ScanReader.reverseCode) (.mk (.fst .arg) (.literal .nil))
  .app (.lam finishTree) (.app (.literal p) (.mk (.snd .arg) w))

def code (p : T) := T.pair (queryBody p) .nil

def verdict (h : T) (w : List Bool) (y : T) :=
  match y with
  | .nil => (buffer h w,true)
  | .pair x t => (.pair x t,false)

theorem query_call {p h y : T} {c : ℕ} (w : List Bool) (proof : Call p (.pair h (.bits w)) y c) :
    let v := verdict h w y
    Call (code p) (buffer h w) (.pair v.1 (.bit v.2)) (c+24*w.length+80) := by
  intro v
  let ρ := frame (queryBody p) (buffer h w) .nil
  have a : Within .arg ρ (buffer h w) 2 := Within.arg
  have step := ScanReader.reverse w.reverse [] ρ
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at step
  have u := Within.app Within.lam (Within.mk a.left Within.literal) step
  have r := proof.run (Within.literal (ρ:=ρ)) (Within.mk a.right u)
  have done : Within finishTree (frame finishTree y ρ) (.pair v.1 (.bit v.2)) 12 := by
    cases y with
    | nil =>
      change Within finishTree (frame finishTree .nil ρ) (.pair (buffer h w) (.bit true)) 12
      exact (Within.arg.no (Within.outer.left.mk Within.literal)).mono (by decide)
    | pair x y =>
      change Within finishTree (frame finishTree (.pair x y) ρ) (.pair (.pair x y) (.bit false)) 12
      exact (Within.arg.yes (Within.arg.mk Within.literal)).mono (by decide)
  exact Call.body ((Within.app Within.lam r done).mono (by omega))

def room (z c M W : ℕ) := 80*(4*M+z+2)+40*W+c+24*M+130
def fee (p : T) (z c M W : ℕ) := TreeIO.cubic (code p) (room z c M W)
def query (p : T) := ScanReader.link.subcall (TreeIO.body (code p))
def lap (p : T) := Offer.block.seq (query p).draw
def process (p : T) := (query p).draw.seq ((lap p).again .second)

def work (p : T) (z c M W : ℕ) := fee p z c M W+1+(M*(fee p z c M W+9)+1)

def stateAt (h : T) (w : List Bool) (y : T) :=
  let v := verdict h w y
  state w v.1 v.2

theorem call_exec {p h y : T} {c M W : ℕ} (w : List Bool) (len : w.length≤M)
    (proof : Call p (.pair h (.bits w)) y c) (size : width y≤W) :
    (query p).Exec (waiting h w) (stateAt h w y) (fee p (width h) c M W) := by
  obtain ⟨a,ha⟩ : ∃ a, width (buffer h w) ≤ a ∧ a=4*M+width h+2 := by
    refine ⟨_,?_,rfl⟩
    have h' := Genus.width_bits w.reverse
    rw [List.length_reverse] at h'
    unfold buffer
    rw [TreeIO.pair_width]
    omega
  have b : width (verdict h w y).1 ≤ 4*M+width h+2+W := by
    cases y <;> simp only [verdict] at * <;> omega
  have l : TreeIO.visits (buffer h w) (verdict h w y).1 (c+24*w.length+80)≤room (width h) c M W := by
    unfold TreeIO.visits room
    omega
  apply ScanReader.link.subrun ((TreeIO.one (query_call w proof)).mono (TreeIO.cubic_bound _ _ _ _ _ _ l))
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i e; cases i <;> first | rfl | cases e

private theorem exact_wait (h : T) (w : List Bool) : stateAt h w .nil=waiting h w := rfl
private theorem exact_hit (h : T) (w : List Bool) {y : T} (ne : y≠.nil) :
    stateAt h w y=state w y false := by cases y <;> first | rfl | exact (ne rfl).elim

private theorem tick {p h y : T} {c M W : ℕ} (w : List Bool) (b : Bool) (lim : (w++[b]).length≤M)
    (proof : Call p (.pair h (.bits (w++[b]))) y c) (size : width y≤W) :
    (lap p).Exec (waiting h w) (stateAt h (w++[b]) y) [b] (6+1+fee p (width h) c M W) := by
  have push : Offer.block.Exec (waiting h w) (waiting h (w++[b])) [b] 6 := by
    unfold waiting state buffer
    rw [List.reverse_append]
    exact Offer.exec h w.reverse b
  exact push.seq (call_exec (w++[b]) lim proof size).draw

variable {A : Type} {p h : T} {c M W : ℕ} {r : Reader A} {a : A} {R : A→T→Prop} {u : List Bool}

private theorem advance (g : Ready r p h c M W R) (w u : List Bool)
    (hit : r.read (w++u)=some (a,[])) (lim : (w++u).length≤M)
    (short : ∀ v : List Bool, v <+: u → v.length<u.length → r.read (w++v)=none) :
    ∀ y,
      (match r.read w with | none => y=.nil | some q => y≠.nil ∧ R q.1 y) →
      ∃ t, R a t ∧ ((lap p).again .second).Exec (stateAt h w y) (state (w++u) t false) u
        (u.length*(fee p (width h) c M W+9)+1) := by
  induction u generalizing w with
  | nil =>
    rw [List.append_nil] at hit lim ⊢
    intro y good
    rw [hit] at good
    obtain ⟨ne,ok⟩ := good
    rw [exact_hit h w ne,List.length_nil,Nat.zero_mul]
    exact ⟨y,ok,Draw.Block.Travel.exit (P:=lap p) (i:=.second)
      (s:=state w y false) (n:=0) (Draw.Runs.refl _ _) rfl⟩
  | cons b u ih =>
    intro y good
    have miss := short [] (by simp) (by simp)
    rw [List.append_nil] at miss
    rw [miss] at good
    subst y
    rw [exact_wait]
    have eq : w++(b::u)=(w++[b])++u := by simp
    rw [eq] at hit lim ⊢
    have small : (w++[b]).length≤M := by
      apply Nat.le_trans ?_ lim
      simpa only [List.length_append] using (Nat.le_add_right (w++[b]).length u.length)
    obtain ⟨t,proof,size,ok⟩ := g (w++[b]) small
    have body := tick w b small proof size
    obtain ⟨z,rep,tail⟩ := ih (w++[b]) hit lim (by
      intro v hv lt
      obtain ⟨rest,eq⟩ := hv
      rw [List.append_assoc,List.singleton_append]
      exact short (b::v) ⟨rest,by rw [List.cons_append,eq]⟩ (by simpa using lt)) t ok
    refine ⟨z,rep,?_⟩
    have h' := Draw.Runs.trans (Draw.Block.Exec.travel (P:=lap p) (i:=Port.second) body (by nofun)) tail
    apply Draw.Runs.mono h'
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem run (g : Ready r p h c M W R) (hit : r.read u=some (a,[])) (len : u.length≤M) :
    ∃ t, R a t ∧ (process p).Exec (waiting h []) (state u t false) u (work p (width h) c M W) := by
  obtain ⟨q,eq,_,short⟩ := BitTape.Observe.trace hit
  rw [List.append_nil] at eq
  subst q
  obtain ⟨y,proof,size,ok⟩ := g [] (Nat.zero_le _)
  obtain ⟨t,rep,step⟩ := advance g [] u hit len (by simpa using short) y ok
  refine ⟨t,rep,?_⟩
  have init := call_exec (M:=M) [] (Nat.zero_le _) proof size
  exact (init.draw.seq step).mono
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _) _)

theorem rate {X : ℕ → Type} {z c M W : Cost X} (p : T)
    (hz : Rate 0 z) (hc : Rate 0 c) (hm : Rate 0 M) (hw : Rate 0 W) :
    Rate (X:=X) 0 (fun N x => work p (z N x) (c N x) (M N x) (W N x)) := by
  have cn (n : ℕ) := Rate.c (X:=X) n
  have r : Rate 0 (fun N x => room (z N x) (c N x) (M N x) (W N x)) :=
    (((((cn 80).left ((((cn 4).left hm).add hz).add (cn 2))).add ((cn 40).left hw)).add hc).add
      ((cn 24).left hm)).add (cn 130)
  have s : Rate 0 (fun N x => fee p (z N x) (c N x) (M N x) (W N x)) := by
    simpa only [zero_add,fee] using TreeIO.cubic_rate (code p) r
  exact (s.add (cn 1)).add ((hm.left (s.add (cn 9))).add (cn 1))

end BitTape.Private.Observe
#print axioms BitTape.Private.Observe.run
