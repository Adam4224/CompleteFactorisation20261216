module

public import BitYSparseTable

@[expose] public section

/-! Tabulated coefficient addition over the binary field. Both
operands are bound before the per-digit callback begins. -/
namespace BitYSparseCode
open BitXCode BitYCost
open BitSparseCorePrice (Packed pack add)
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
variable {x y ρ p q r : T} {i j k w : ℕ}

def xorCode (p q : T) : T :=
  .branch p q (.branch q (.literal (num 1)) (.literal .nil))

theorem bits_cases (z : ZMod 2) : z=0 ∨ z=1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem xor_eval {a b : ZMod 2} (hx : RZ 2 a x) (hy : RZ 2 b y)
    (ep : Within p ρ x i) (eq : Within q ρ y j) :
    Within (xorCode p q) ρ (residue 2 (a+b)) (i+j+3) := by
  rcases bits_cases a with rfl|rfl
  · rw [zero_add]
    change x=.nil at hx
    subst x
    change y=residue 2 b at hy
    subst y
    exact (ep.no eq).mono (by omega)
  · change x=num 1 at hx
    subst x
    rcases bits_cases b with rfl|rfl
    · rw [add_zero]
      change y=.nil at hy
      subst y
      exact (ep.positive (by decide) (eq.no .literal)).mono (by omega)
    · rw [show (1:ZMod 2)+1=0 by decide]
      change y=num 1 at hy
      subst y
      exact (ep.positive (by decide) (eq.positive (by decide) .literal)).mono (by omega)

def bitStep : T :=
  xorCode (get (.fst (.snd (index 1))) .arg) (get (.snd (.snd (index 1))) .arg)
def pairAdd : T := make (.fst .arg) bitStep
def addPacked (w a b : T) : T := .app (.lam pairAdd) (.mk w (.mk a b))
def zeroPacked (w : T) : T := make w (.literal .nil)

def packCost (w : ℕ) := w*(44*w.size+67)+w*(71*w.size+104)+50

theorem add_packed {a b : Packed w} (ha : RPacked w a x) (hb : RPacked w b y)
    (ew : Within p ρ (num w) i) (ea : Within q ρ x j) (eb : Within r ρ y k) :
    ∃ z,Within (addPacked p q r) ρ z (i+j+k+packCost w) ∧ RPacked w (add a b) z := by
  let env := T.pair (.pair (num w) (.pair x y)) (.pair pairAdd ρ)
  have width : Within (.fst .arg) env (num w) 3 := Within.arg.left
  have each (l : Fin w) : ∃ t, Within bitStep (.pair (num l.val) (.pair bitStep env)) t
      (44*w.size+67) ∧ RZ 2 (a.get l+b.get l) t := by
    have cap := idx 1 (.pair (num w) (.pair x y)) (env:=.pair (num l.val) (.pair bitStep env)) rfl
    obtain ⟨u,ep,hp⟩ := get_eval ha cap.right.left l .arg
    obtain ⟨v,eq,hq⟩ := get_eval hb cap.right.right l .arg
    exact ⟨_,(xor_eval hp hq ep eq).mono (by omega),rfl⟩
  obtain ⟨z,ez,hz⟩ := make_eval width (f:=fun l=>a.get l+b.get l) each
  exact ⟨_,(Within.lam.app (ew.mk (ea.mk eb)) ez).mono (by unfold packCost; omega),hz⟩

theorem zero_packed (ew : Within p ρ (num w) i) :
    ∃ z,Within (zeroPacked p) ρ z (i+packCost w) ∧ RPacked w (pack 0) z := by
  have each (l : Fin w) : ∃ t, Within (.literal .nil)
      (.pair (num l.val) (.pair (.literal .nil) ρ)) t (44*w.size+67) ∧ RZ 2 0 t :=
    ⟨.nil,Within.literal.mono (by omega),rfl⟩
  obtain ⟨z,ez,hz⟩ := make_eval ew (R:=RZ 2) (f:=fun _=>0) each
  exact ⟨z,ez.mono (by unfold packCost; omega),hz⟩

end BitYSparseCode
set_option linter.hashCommand false in
#print axioms BitYSparseCode.add_packed
