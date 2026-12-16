module

public import BitTapeScanTest

@[expose] public section

/-! Prefix detection on a fresh suffix. No assumption about the length
of the rest of the comparison word occurs in the charge. -/
noncomputable section
namespace BitTape.ScanReader
open BitXCode (T)
open BitYCost (Within Call)
open BitTape.Pair (Port setup)
open TreeIO (width tape frame)
open FairStoppedSuffix (Reader)
open Observe (Parses)
open BitYBackend (Rate Cost)
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option synthInstance.maxSize 23000
variable {A : Type} {p h : T} {c : ℕ} {r : Reader A} {a : A} {w t u : List Bool}

theorem advance (g : Parses r p h c) (hit : r.read (w++u)=some (a,[]))
    (short : ∀ v : List Bool, v <+: u → v.length < u.length →
      r.read (w++v)=none)
    (lim : (w++u).length≤limit c) :
    ((lap p).again .second).Exec (current r h w) (stopped h (w++u)) u
      (u.length*(fee p (width h) c+9)+1) := by
  induction u generalizing w with
  | nil =>
    rw [List.append_nil] at hit ⊢
    rw [List.length_nil,Nat.zero_mul]
    unfold current
    rw [hit]
    exact Draw.Block.Travel.exit (P:=lap p) (i:=.second)
      (s:=stopped h w) (n:=0) (Draw.Runs.refl _ _) rfl
  | cons b u ih =>
    have miss := short [] (by simp) (by simp)
    rw [List.append_nil] at miss
    have e : current r h w=waiting h w := by unfold current;rw [miss];rfl
    have eq : w++(b::u)=(w++[b])++u := by simp
    rw [eq] at hit lim ⊢
    rw [e]
    have pay := ih (w:=w++[b]) hit (by
      intro v hv lt
      obtain ⟨t,g⟩ := hv
      rw [List.append_assoc,List.singleton_append]
      exact short (b::v) ⟨t,by rw [List.cons_append,g]⟩ (by simpa using lt)) lim
    have one := step g b (w:=w) (by simp at lim ⊢;omega)
    have t := Draw.Runs.trans (Draw.Block.Exec.travel (P:=lap p) (i:=Port.second)
      one (by nofun)) pay
    apply Draw.Runs.mono t
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem run (g : Parses r p h c) (hit : r.read u=some (a,[])) :
    (process p).Exec (waiting h []) (stopped h u) u (work p (width h) c) := by
  have lim : u.length≤limit c := Observe.limit g hit
  obtain ⟨v,e,_,short⟩ := Observe.trace hit
  rw [List.append_nil] at e
  subst v
  have scan := advance g (w:=[]) (u:=u) hit short lim
  exact ((ask g (w:=[]) (Nat.zero_le _)).draw.seq scan).mono
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ lim) _) _)


theorem consumed (g : Parses r p h c) (e : r.read w=some (a,t)) :
    ∃ u, w=u++t ∧ u.length ≤ limit c ∧ r.read u=some (a,[]) ∧
      (process p).Exec (waiting h []) (stopped h u) u (work p (width h) c) := by
  obtain ⟨u,l,f,_⟩ := Observe.trace e
  exact ⟨u,l,Observe.limit g f,f,run g f⟩

theorem rate {X : ℕ → Type} {d : ℝ} {z n : Cost X} (p : T)
    (shape : Rate d z) (calls : Rate d n) :
    Rate (4*d) (fun N x => work p (z N x) (n N x)) := by
  have ct (u : ℕ) := (Rate.c (X:=X) u).widen shape.sign
  have lim : Rate d (fun N x => limit (n N x)) :=
    ((Rate.c 10).left calls).add (ct 1)
  have v : Rate d (fun N x => visits (n N x) (limit (n N x))) :=
    (calls.add ((Rate.c 24).left lim)).add (ct 60)
  have r : Rate d (fun N x => room (z N x) (n N x)) :=
    (((Rate.c 80).left ((((Rate.c 4).left lim).add shape).add (ct 2))).add v).add (ct 40)
  have f := TreeIO.cubic_rate (code p) r
  have lo := shape.sign
  have a := f.add ((Rate.c 1).widen f.sign)
  have b := lim.mul (f.add ((Rate.c 9).widen f.sign))
  exact (a.widen (by linarith : d+(d+d) ≤ 4*d)).add
    ((b.widen (by linarith : d+(d+(d+d)) ≤ 4*d)).add ((ct 1).widen (by linarith)))

end BitTape.ScanReader
#print axioms BitTape.ScanReader.consumed
#print axioms BitTape.ScanReader.rate
