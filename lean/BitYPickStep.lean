module

public import BitYIndexRead
public import BitYExactRate

@[expose] public section

/-! Installed local selector loop. A successful finite index reaches
one recursive table on the returned suffix and invokes the current
selector only if the tail succeeded. -/
namespace BitYPick
open BitXCode BitYCost
open BitXCode (index)
open BitYSparseCode (idx push)
open BitYSeedBuild (put curry)
open BitYDelayed (delay tail)
open BitYCarried (vec takeSize)
open BitYIndexRead (record counted fee)
open KalaiFactoredBits (readIndex IndexRead)
noncomputable section
set_option maxRecDepth 34000
set_option maxHeartbeats 9800000
variable {x y s t u f g r p q z η ρ : T} {a b c i j k l m n K W : ℕ} {bits w bits' : List Bool}

noncomputable def step := YPrograms.code.KalaiLocalRootCRT.chooseAll._f
noncomputable def body := step.right.right.right.right.right.right
noncomputable def base (D : ℤ) (b : ℕ) (ρ : T) :=
  put [integer D,num b] (curry 6 body) ρ
noncomputable def handler (e : T) := T.pair body.lam.lam.lam e
noncomputable def frame (e x r t : T) :=
  push t body.lam (push r body.lam.lam (push x body.lam.lam.lam e))
noncomputable def env (e x r t : T) (bits : List Bool) :=
  push (.bits bits) body (frame e x r t)

theorem get (sz : m.size ≤ W) {d : T} {l : ℕ}
    (hx : Within x ρ (num m) i) (hb : Within y ρ (num b) j) (hw : Within d ρ (.bits bits) l) :
    Within (((YPrograms.code.KalaiFactoredBits.readIndex.app x).app y).app d) ρ
      (record (readIndex m b bits)) (i+j+l+fee W b+6) :=
  (Within.app (.app (.app .lam hx .lam) hb .lam) hw (counted sz b bits ρ)).mono (by omega)

theorem under (hn : s.left=num m) (lt : n < m) {a b e : T} {i j : ℕ}
    (h : Within a e (num n) i) (t : Within b e s.left j) :
    Within ((ltCode.app a).app b) e (.bit true) (i+j+38*m.size+40) := by
  rw [hn] at t
  have q := BitYPre.lt_apply h t
  rw [decide_eq_true lt] at q
  have l := min_le_right n.size m.size
  exact q.mono (by omega)

def Recur (r t : T) (w : List Bool) (u : T) (K : ℕ) :=
  ∃ f g i j k, Call r .nil f i ∧ Call f t g j ∧ Call g (.bits w) u k ∧ i+j+k≤K

theorem previous (h : Recur r t w u K)
    {a b c e : T} {i j l : ℕ}
    (hr : Within a e r i) (ht : Within b e t j) (hw : Within c e (.bits w) l) :
    Within ((((T.arg.app T.nil.literal).lam.app a).app b).app c) e u (i+j+l+K+10) := by
  obtain ⟨_,_,_,_,_,r,s,t,v⟩ := h
  exact (t.run (s.run (Within.app .lam hr (r.run .arg .literal)) ht) hw).mono (by omega)

theorem select (h : Call f (num i) y K)
    {a b e : T} {j k : ℕ} (hf : Within a e f j) (hi : Within b e (num i) k) :
    Within (.app a b) e y (j+k+K+1) := h.run hf hi

noncomputable def here (D : ℤ) (b : ℕ) (ρ : T) (a : ℕ) (x r s t : T) (bits : List Bool) :=
  env (base D b ρ) (.pair (num a) x) r (.pair s t) bits

variable {D : ℤ}
theorem empty (e t : T) (bits : List Bool) :
    Within body (env e .nil .nil t bits) (.pair (.pair .nil .nil) (.bits bits)) 500 := by
  have q := within_eval% body at (env e .nil .nil t bits) using []
  exact q.mono (by decide)

theorem failed (sz : m.size ≤ W) (h : s.left=num m)
    (no : readIndex m b bits = ⟨none,w,c⟩) (D : ℤ) (a : ℕ) (ρ x r t : T) :
    Within body (here D b ρ a x r s t bits) (.pair .nil (.bits w)) (fee W b+900) := by
  have rd {α β γ e : T} {i j k : ℕ}
      (p : Within α e (num m) i) (q : Within β e (num b) j) (l : Within γ e (.bits bits) k) :
      Within (((YPrograms.code.KalaiFactoredBits.readIndex.app α).app β).app γ) e
        (record ⟨none,w,c⟩) (i+j+k+fee W b+6) := by
    have z := get sz p q l
    rw [no] at z
    exact z
  have y := within_eval% body at (here D b ρ a x r s t bits) using [rd,takeSize h]
  exact y.mono (by omega)

theorem picked (sz : m.size ≤ W) (h : s.left=num m)
    (yes : readIndex m b bits = ⟨some i,w,c⟩) (lt : i < m)
    (prev : Recur r t w (.pair (.pair u .nil) (.bits bits')) K)
    (call : Call s.right.left (num i) y j) (D : ℤ) (a : ℕ) (ρ x : T) :
    Within body (here D b ρ a x r s t bits)
      (.pair (.pair (.pair y u) .nil) (.bits bits')) (fee W b+K+j+38*W+1400) := by
  have rd {α β γ e : T} {i' j k : ℕ}
      (p : Within α e (num m) i') (q : Within β e (num b) j) (l : Within γ e (.bits bits) k) :
      Within (((YPrograms.code.KalaiFactoredBits.readIndex.app α).app β).app γ) e
        (record ⟨some i,w,c⟩) (i'+j+k+fee W b+6) := by
    have z := get sz p q l
    rw [yes] at z
    exact z
  have v := within_eval% body at (here D b ρ a x r s t bits)
    using [rd,takeSize h,under h lt,previous prev,select call]
  exact v.mono (by omega)

theorem missing (sz : m.size ≤ W) (h : s.left=num m)
    (yes : readIndex m b bits = ⟨some i,w,c⟩) (lt : i < m)
    (prev : Recur r t w (.pair .nil (.bits bits')) K)
    (D : ℤ) (a : ℕ) (ρ x : T) :
    Within body (here D b ρ a x r s t bits)
      (.pair .nil (.bits bits')) (fee W b+K+38*W+1400) := by
  have rd {α β γ e : T} {i' j k : ℕ}
      (p : Within α e (num m) i') (q : Within β e (num b) j) (l : Within γ e (.bits bits) k) :
      Within (((YPrograms.code.KalaiFactoredBits.readIndex.app α).app β).app γ) e
        (record ⟨some i,w,c⟩) (i'+j+k+fee W b+6) := by
    have z := get sz p q l
    rw [yes] at z
    exact z
  have v := within_eval% body at (here D b ρ a x r s t bits)
    using [rd,takeSize h,under h lt,previous prev]
  exact v.mono (by omega)
end
end BitYPick
#print axioms BitYPick.picked
