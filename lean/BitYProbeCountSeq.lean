module

public import BitYProbeCountStep

@[expose] public section

/-! The existing dependent paid sequence, including the shifted draw
closures and subsequent finite-function reads of the returned tuple. -/
namespace BitYProbeCount
open BitXCode BitYCost BitProbePaidLoops
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

def FinCalls {m : ℕ} {S : Fin m → Type} (Q : ∀ i, Rel (S i)) (C : ℕ) :
    Rel (∀ i, S i) := fun f v =>
  ∀ i, ∃ t, Call v (num i.val) t C ∧ Q i (f i) t

variable {m K A P : ℕ} {S : Fin m → Type} {Q : ∀ i, Rel (S i)} {v : T}

theorem FinCalls.value {f : ∀ i, S i} (h : FinCalls Q K f v) : Arrow (RF m) Q f v := by
  rintro i _ rfl
  obtain ⟨t,c,r⟩ := h i
  exact ⟨t,c.value,r⟩

def access (m : ℕ) := m*(15*m.size+30)
theorem access_succ (m : ℕ) :
    access m + 15*(m+1).size+30 ≤ access (m+1) := by
  have sz := Nat.size_le_size (show m ≤ m+1 by omega)
  have := Nat.mul_le_mul_left m (show 15*m.size+30 ≤ 15*(m+1).size+30 by omega)
  unfold access
  rw [Nat.succ_mul m]
  omega

theorem attach_count (m : ℕ) {S : Fin (m+1) → Type} (Q : ∀ i, Rel (S i)) (ρ : T) :
    Realizes (Arrow (Q 0) fun _ => Arrow (FinCalls (fun i : Fin m => Q i.succ) (access m))
      fun _ => FinCalls Q (access (m+1))) (@Fin.cases m S) finCaseCode ρ := by
  apply Realizes.lam
  intro z zv hz
  apply Realizes.lam
  intro f fv hf
  refine ⟨_,.lam,?_⟩
  intro i
  have lim := access_succ m
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Fin.cases_zero,Fin.val_zero,num_zero]
    exact ⟨zv,Call.body ((Within.no Within.arg
      (exact_cost (BitYTrie.frame_counted 2 zv rfl))).mono (by omega)),hz⟩
  · obtain ⟨t,c,r⟩ := hf j
    rw [Fin.cases_succ,Fin.val_succ]
    have size := Nat.size_le_size (show j.val+1 ≤ m+1 by omega)
    exact ⟨t,Call.body ((Within.arg.positive (Nat.succ_pos j.val)
      (c.run (exact_cost (BitYTrie.frame_counted 1 fv rfl)) (pred .arg))).mono
        (by omega)),r⟩

def DrawCalls {m : ℕ} {S : Fin m → Type} (Q : ∀ i, Rel (S i))
    (draw : ∀ i, List Bool → Run (S i)) (u : T) (A K : ℕ) : Prop :=
  ∀ i, ∃ f, Call u (num i.val) f A ∧ ∀ bits, ∃ z, Call f (.bits bits) z K ∧
    RRun (Q i) (draw i bits) z

def seqCost (m A K P : ℕ) :=
  m*(A+K+access m+100*m.size+100*P.size+1100)+20

theorem seqCost_succ (m A K P : ℕ) :
    seqCost m (A+15*(m+1).size+30) K P + (A+K+100*(m+1).size+100*P.size+1100)
    ≤ seqCost (m+1) A K P := by
  have sz := Nat.size_le_size (show m ≤ m+1 by omega)
  have l := access_succ m
  have := Nat.mul_le_mul_left m (show A+15*(m+1).size+30+K+access m+100*m.size+100*P.size+1100 ≤
    A+K+access (m+1)+100*(m+1).size+100*P.size+1100 by omega)
  unfold seqCost
  rw [Nat.succ_mul m]
  omega

theorem seq_width (m : ℕ) {S : Fin m → Type} (draw : ∀ i, List Bool → Run (S i))
    (bits : List Bool) (P : ℕ) (h : ∀ i xs, (draw i xs).2 ≤ P) :
    (seq m draw bits).2.size ≤ m.size+P.size+4 := by
  have lim := Nat.size_le_size (seq_bound m draw bits P h)
  have h1 := BitYArithmetic.size_add P 1
  have h2 := BitYArithmetic.size_mul m (P+1)
  have h3 := BitYArithmetic.size_add (m*(P+1)) 1
  rw [Nat.size_one] at h1 h3
  omega

theorem seq_loop (ρ : T) (m : ℕ) {S : Fin m → Type} (Q : ∀ i, Rel (S i))
    (draw : ∀ i, List Bool → Run (S i)) (u : T) (hd : DrawCalls Q draw u A K)
    (h : ∀ i xs, (draw i xs).2 ≤ P) (bits : List Bool) :
    ∃ z, Within paidSeqLoop (SeqFrame ρ m u (.bits bits)) z (seqCost m A K P) ∧
      RRun (FinCalls Q (access m)) (seq m draw bits) z := by
  induction m generalizing A u bits with
  | zero =>
    rw [seq]
    refine ⟨_,(Within.no Within.arg.left
      ((((Within.lam.mk .literal).mk Within.arg.right.right).mk .literal).mk .literal)).mono ?_,
      _,_,rfl,⟨_,rfl,_,_,rfl,⟨_,rfl,fun i => Fin.elim0 i⟩,bool_bits _⟩,rfl⟩
    simp [seqCost]
  | succ m ih =>
    let cap := SeqFrame ρ (m+1) u (.bits bits)
    let tQ := fun i : Fin m => Q i.succ
    let tD := fun i : Fin m => draw i.succ
    obtain ⟨f,ef,d⟩ := hd 0
    obtain ⟨z,ez,hz⟩ := d bits
    have ctx : Within .arg cap (.pair (num (m+1)) (.pair u (.bits bits))) 2 := .arg
    have head := ez.run (ef.run ctx.right.left .literal) ctx.right.right
    let body := T.app (.snd .outer) (.mk (.app predCode (.fst (BitXCode.index 1))) (.mk paidShiftCode .arg))
    have tail : TailCalls (FinCalls tQ (access m)) (seq m tD) (.pair body cap)
        (seqCost m (A+15*(m+1).size+30) K P + 15*(m+1).size+30)
        (m.size+P.size+4) := by
      intro rest
      let frame := T.pair (.bits rest) (.pair body cap)
      let shift := T.app (.fst (.snd (BitXCode.index 2))) (.app succCode .arg)
      have shifted : DrawCalls tQ tD (.pair shift frame) (A+15*(m+1).size+30) K := by
        intro i
        obtain ⟨g,eg,hg⟩ := hd i.succ
        let arg := T.pair (num i.val) (.pair shift frame)
        have q := exact_cost (BitYTrie.frame_counted 2 (.pair (num (m+1)) (.pair u (.bits bits)))
          (ρ:=arg) rfl)
        have sz := Nat.size_le_size (show i.val ≤ m+1 by omega)
        exact ⟨g,Call.body ((eg.run q.right.left (succ .arg)).mono (by omega)),hg⟩
      obtain ⟨y,ey,hy⟩ := ih tQ tD _ shifted (fun i => h i.succ) rest
      have count := exact_cost (BitYTrie.frame_counted 1 (.pair (num (m+1)) (.pair u (.bits bits)))
        (ρ:=frame) rfl)
      exact ⟨y,Call.body ((Within.app Within.outer.right
        ((pred count.left).mk (Within.lam.mk .arg)) ey).mono (by omega)),hy,
        seq_width m tD rest P (fun i => h i.succ)⟩
    obtain ⟨y,ey,hy⟩ := step_count head hz Within.lam tail (attach_count m Q cap)
    rw [seq]
    have fee := Nat.size_le_size (h 0 bits)
    have sz := Nat.size_le_size (show m ≤ m+1 by omega)
    have lim := seqCost_succ m A K P
    exact ⟨y,(ctx.left.positive (Nat.succ_pos m) ey).mono (by omega),hy⟩

end BitYProbeCount

set_option linter.hashCommand false in
#print axioms BitYProbeCount.seq_loop
