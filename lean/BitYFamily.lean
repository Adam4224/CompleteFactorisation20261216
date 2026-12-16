module

public import BitYProbeCountSeq

@[expose] public section

/-! Count the existing main-then-auxiliary family driver. The output
has a priced lookup operation as well as an ordinary value relation. -/
namespace BitYFamily
open BitXCode BitYCost BitYProbeCount BitProbePaidLoops
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

def slot {m : ℕ} : Option (Fin m) → T
  | none => .nil
  | some i => .pair (num i.val) .nil

variable {m A K P : ℕ} {S : Option (Fin m) → Type} {Q : ∀ i, Rel (S i)}
  {draw : ∀ i, List Bool → Run (S i)} {u : T}

def Lookups (Q : ∀ i, Rel (S i)) (C : ℕ) : Rel (∀ i, S i) := fun f v =>
  ∀ i, ∃ t, Call v (slot i) t C ∧ Q i (f i) t

theorem Lookups.value {f : ∀ i, S i} (h : Lookups Q K f u) :
    Arrow (RO (RF m)) Q f u := by
  intro i z hz
  have eq : z = slot i := by
    cases i with
    | none => exact hz
    | some i => obtain ⟨_,rfl,rfl⟩ := hz; rfl
  subst z
  obtain ⟨t,c,r⟩ := h i
  exact ⟨t,c.value,r⟩

theorem attach (Q : ∀ i, Rel (S i)) (ρ : T) :
    Realizes (Arrow (Q none) (fun _ => Arrow (FinCalls (m:=m) (fun i => Q (some i)) (access m))
      (fun _ => Lookups Q (access m+15))))
      (fun head t i => match i with | none => head | some j => t j) paidAttachCode ρ := by
  apply Realizes.lam
  intro head x hx
  apply Realizes.lam
  intro t y hy
  refine ⟨_,.lam,?_⟩
  intro i
  cases i with
  | none =>
    exact ⟨x,Call.body ((Within.no Within.arg
      (exact_cost (BitYTrie.frame_counted 2 x rfl))).mono (by omega)),hx⟩
  | some i =>
    obtain ⟨v,hv,r⟩ := hy i
    exact ⟨v,Call.body ((Within.yes Within.arg
      (hv.run (exact_cost (BitYTrie.frame_counted 1 y rfl)) Within.arg.left)).mono
        (by omega)),r⟩

def Draws (Q : ∀ i, Rel (S i)) (draw : ∀ i, List Bool → Run (S i)) (u : T) (A K : ℕ) :=
  ∀ i, ∃ f, Call u (slot i) f A ∧ ∀ bits, ∃ z, Call f (.bits bits) z K ∧
    RRun (Q i) (draw i bits) z

def familyEnv (ρ u : T) (m : ℕ) (bits : List Bool) :=
  T.pair (.bits bits) (.pair paidFamilyBody (.pair u (.pair (.lam paidFamilyBody)
    (.pair (num m) (.pair (.lam (.lam paidFamilyBody)) ρ)))))

def price (m A K P : ℕ) :=
  A+K+seqCost m (A+15) K P+100*P.size+64*m.size+700

theorem body (ρ : T) (hd : Draws Q draw u A K) (h : ∀ i xs, (draw i xs).2 ≤ P)
    (bits : List Bool) :
    ∃ v, Within paidFamilyBody (familyEnv ρ u m bits) v (price m A K P) ∧
      RRun (Lookups Q (access m+15)) (family m draw bits) v := by
  let cap := familyEnv ρ u m bits
  let tQ := fun i : Fin m => Q (some i)
  let tD := fun i : Fin m => draw (some i)
  obtain ⟨f,ef,d⟩ := hd none
  obtain ⟨z,ez,hz⟩ := d bits
  have efun := exact_cost (BitYTrie.frame_counted 1 u (ρ:=cap) rfl)
  have head := ez.run (ef.run efun .literal) Within.arg
  let shift := T.app (BitXCode.index 2) (.mk .arg (.literal .nil))
  let g := T.pair shift cap
  let t := T.pair paidSeqBody (.pair g (.pair (.lam paidSeqBody)
    (.pair (num m) (.pair (.lam (.lam paidSeqBody)) cap))))
  have shifted : DrawCalls tQ tD g (A+15) K := by
    intro i
    obtain ⟨b,eb,hb⟩ := hd (some i)
    have q := exact_cost (BitYTrie.frame_counted 2 u (ρ:=.pair (num i.val) g) rfl)
    exact ⟨b,Call.body ((eb.run q (Within.arg.mk .literal)).mono (by omega)),hb⟩
  have tail : TailCalls (FinCalls tQ (access m)) (seq m tD) t
      (seqCost m (A+15) K P+20) (m.size+P.size+4) := by
    intro rest
    let env := T.pair (.bits rest) t
    obtain ⟨y,ey,hy⟩ := seq_loop env m tQ tD g shifted (fun i => h (some i)) rest
    have count := exact_cost (BitYTrie.frame_counted 2 (num m) (ρ:=env) rfl)
    have fn := exact_cost (BitYTrie.frame_counted 1 g (ρ:=env) rfl)
    exact ⟨y,Call.body ((Within.app .lam (count.mk (fn.mk .arg)) ey).mono (by omega)),hy,
      seq_width m tD rest P (fun i => h (some i))⟩
  have cnt := exact_cost (BitYTrie.frame_counted 2 (num m) (ρ:=cap) rfl)
  have et : Within (.app (.app paidSeqCode (BitXCode.index 2)) familyShiftCode) cap t 12 :=
    (Within.app (Within.app .lam cnt .lam) .lam .lam).mono (by decide)
  obtain ⟨y,ey,hy⟩ := step_count head hz et tail (attach Q cap)
  have fee := Nat.size_le_size (h none bits)
  exact ⟨y,ey.mono (by unfold price; omega),hy⟩

end BitYFamily
set_option linter.hashCommand false in
#print axioms BitYFamily.body
